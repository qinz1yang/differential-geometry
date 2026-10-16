import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

private theorem exists_continuous_kernel_frame : ∀ {d r' s : ℕ} (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K →
    ∀ (B : (Fin d → ℝ) → Matrix (Fin r') (Fin (n - 1)) ℝ), ContinuousOn B K →
    (∀ y ∈ K, Function.Surjective (B y).mulVec) → s + r' = n - 1 →
    ∃ F : (Fin d → ℝ) → Fin s → (Fin (n - 1) → ℝ), ContinuousOn F K ∧
      ∀ y ∈ K, LinearIndependent ℝ (F y) ∧ ∀ i, (B y).mulVec (F y i) = 0 := by
  classical
  intro d r' s K hK hKc B hB hsurj hsN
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
  let Φ : Matrix (Fin r') (Fin (n - 1)) ℝ → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun X =>
    1 - X.transpose * (((X * X.transpose).det)⁻¹ • (X * X.transpose).adjugate) * X
  have hΦinv : ∀ X : Matrix (Fin r') (Fin (n - 1)) ℝ, (X * X.transpose).det ≠ 0 →
      Φ X = 1 - X.transpose * (X * X.transpose)⁻¹ * X := by
    intro X hX
    simp only [Φ, Matrix.inv_def, Ring.inverse_eq_inv']
  have hΦc : ContinuousOn Φ {X | (X * X.transpose).det ≠ 0} := by
    have hΨ : Continuous (fun p : ℝ × Matrix (Fin r') (Fin (n - 1)) ℝ =>
        1 - p.2.transpose * (p.1 • (p.2 * p.2.transpose).adjugate) * p.2) := by
      refine continuous_const.sub ?_
      refine Continuous.matrix_mul (Continuous.matrix_mul continuous_snd.matrix_transpose ?_)
        continuous_snd
      exact continuous_fst.smul (Continuous.matrix_adjugate
        (continuous_snd.matrix_mul continuous_snd.matrix_transpose))
    have hc : ContinuousOn (fun X : Matrix (Fin r') (Fin (n - 1)) ℝ => ((X * X.transpose).det)⁻¹)
        {X | (X * X.transpose).det ≠ 0} :=
      ((continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_det).continuousOn.inv₀
        fun X hX => hX
    refine (hΨ.comp_continuousOn (hc.prodMk continuousOn_id)).congr fun X _ => ?_
    simp only [Φ, Function.comp_apply, id]
  let P : (Fin d → ℝ) → (Fin (n - 1) → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) := fun y =>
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
  have hrange : ∀ y ∈ K, LinearMap.range (P y : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ)) =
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
      Module.finrank ℝ (LinearMap.range (P y : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ))) = s := by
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


private theorem linearIndependent_finCons_of_kernel_and_orthogonal : ∀ {N m' r : ℕ} (hN : N = m' + 1) (A : Matrix (Fin r) (Fin (n - 1)) ℝ)
    (x h : Fin (n - 1) → ℝ) (F : Fin m' → Fin (n - 1) → ℝ) (S : Fin N → Fin (n - 1) → ℝ),
    (∀ i : Fin N, S i = if hi : (i : ℕ) = 0 then h else F ⟨(i : ℕ) - 1, by omega⟩) →
    A.mulVec x ≠ 0 → A.mulVec h = 0 → (∀ i, A.mulVec (F i) = 0) → h ≠ 0 →
    (∀ i, h ⬝ᵥ F i = 0) → LinearIndependent ℝ F →
    LinearIndependent ℝ (Fin.cons x S : Fin (N + 1) → Fin (n - 1) → ℝ) := by
  classical
  intro N m' r hN A x h F S hS hAx hAh hAF hh0 hhF hF
  subst hN
  have hS' : S = Fin.cons h F := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hS]; simp
    · rw [hS]
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Fin.cons_succ,
        Nat.add_sub_cancel]
  rw [hS', linearIndependent_finCons, linearIndependent_finCons]
  let dl : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => h ⬝ᵥ v
      map_add' := dotProduct_add _
      map_smul' := fun t v => by simp [dotProduct_smul] }
  refine ⟨⟨hF, fun hmem => ?_⟩, fun hmem => ?_⟩
  · have hle : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker dl := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hhF i
    exact hh0 (dotProduct_self_eq_zero.1 (hle hmem))
  · have hle : Submodule.span ℝ (Set.range (Fin.cons h F : Fin (m' + 1) → Fin (n - 1) → ℝ)) ≤
        LinearMap.ker (Matrix.mulVecLin A) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hAh
      · simpa using hAF j
    exact hAx (by simpa using hle hmem)


private theorem linearIndependent_of_orthogonal_cons : ∀ {d N m' : ℕ} (hN : N = m' + 1) (h : Fin d → ℝ) (F : Fin m' → Fin d → ℝ)
    (S : Fin N → Fin d → ℝ),
    (∀ i : Fin N, S i = if hi : (i : ℕ) = 0 then h else F ⟨(i : ℕ) - 1, by omega⟩) →
    h ≠ 0 → (∀ i, h ⬝ᵥ F i = 0) → LinearIndependent ℝ F → LinearIndependent ℝ S := by
  classical
  intro d N m' hN h F S hS hh0 hhF hF
  subst hN
  have hS' : S = Fin.cons h F := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hS]; simp
    · rw [hS]
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Fin.cons_succ,
        Nat.add_sub_cancel]
  rw [hS', linearIndependent_finCons]
  let dl : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => h ⬝ᵥ v
      map_add' := dotProduct_add _
      map_smul' := fun t v => by simp [dotProduct_smul] }
  refine ⟨hF, fun hmem => ?_⟩
  have hle : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker dl := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hhF i
  exact hh0 (dotProduct_self_eq_zero.1 (hle hmem))


private theorem sign_eq_of_continuousOn_nonzero : ∀ (φ : ℝ → ℝ) (a' b' : ℝ), a' ≤ b' → ContinuousOn φ (Icc a' b') →
    (∀ t ∈ Icc a' b', φ t ≠ 0) → SignType.sign (φ a') = SignType.sign (φ b') := by
  classical
  intro φ a' b' hab hc h0
  have ha := h0 a' ⟨le_rfl, hab⟩
  have hb := h0 b' ⟨hab, le_rfl⟩
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · rw [sign_neg ha', sign_neg hb']
  · obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab hc ⟨ha'.le, hb'.le⟩
    exact absurd hφt (h0 t ht)
  · obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' hab hc ⟨hb'.le, ha'.le⟩
    exact absurd hφt (h0 t ht)
  · rw [sign_pos ha', sign_pos hb']


private theorem sign_blockMat_mul_kernel_complement {ℓ k : ℕ} (hℓn : ℓ ≤ n - 1)
    (hk : k = ℓ) (A : Matrix (Fin k) (Fin (n - 1)) ℝ)
    (SL : Fin ℓ → Fin (n - 1) → ℝ) (SR : Fin (n - 1 - ℓ) → Fin (n - 1) → ℝ)
    (hSR : LinearIndependent ℝ SR) (hASR : ∀ i, A.mulVec (SR i) = 0) :
    let Nmat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      Matrix.of fun a j => if h : (a : ℕ) < ℓ then A (Fin.cast hk.symm ⟨a, h⟩) j else
        SR ⟨(a : ℕ) - ℓ, by omega⟩ j
    let Qm : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      Matrix.of fun a b => A.mulVec (SL b) (Fin.cast hk.symm a)
    SignType.sign (blockMat SL SR).det * SignType.sign Nmat.det = SignType.sign Qm.det := by
  classical
  intro Nmat Qm
  let e' : Fin (n - 1) ≃ Fin ℓ ⊕ Fin (n - 1 - ℓ) :=
    (finCongr (by omega : n - 1 = ℓ + (n - 1 - ℓ))).trans finSumFinEquiv.symm
  let Gm : Matrix (Fin (n - 1 - ℓ)) (Fin (n - 1 - ℓ)) ℝ := Matrix.of fun a b => SR a ⬝ᵥ SR b
  let Cm : Matrix (Fin (n - 1 - ℓ)) (Fin ℓ) ℝ := Matrix.of fun a b => SR a ⬝ᵥ SL b
  have hre : Matrix.reindex e' e' (Nmat * blockMat (SL) (SR)) =
      Matrix.fromBlocks (Qm) 0 Cm Gm := by
    have hNr1 : ∀ (i : Fin (n - 1)) (a : Fin ℓ), (i : ℕ) = a →
        (fun k => Nmat i k) = A (Fin.cast hk.symm a) := by
      intro i a hia
      funext k
      have hi : (i : ℕ) < ℓ := by omega
      simp only [Nmat, Matrix.of_apply, hi, ↓reduceDIte]
      congr 2
      exact Fin.ext hia
    have hNr2 : ∀ (i : Fin (n - 1)) (a : Fin (n - 1 - ℓ)), (i : ℕ) = ℓ + a →
        (fun k => Nmat i k) = SR a := by
      intro i a hia
      funext k
      have hi : ¬ (i : ℕ) < ℓ := by omega
      simp only [Nmat, Matrix.of_apply, hi, ↓reduceDIte]
      have hb : (⟨(i : ℕ) - ℓ, by omega⟩ : Fin (n - 1 - ℓ)) = a := Fin.ext (by simp only; omega)
      rw [hb]
    have hXc1 : ∀ (j : Fin (n - 1)) (b : Fin ℓ), (j : ℕ) = b →
        (fun k => blockMat (SL) (SR) k j) = SL b := by
      intro j b hjb
      funext k
      have hj : (j : ℕ) < ℓ := by omega
      simp only [blockMat, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ), hj⟩ : Fin ℓ) = b := Fin.ext hjb
      rw [hb]
    have hXc2 : ∀ (j : Fin (n - 1)) (b : Fin (n - 1 - ℓ)), (j : ℕ) = ℓ + b →
        (fun k => blockMat (SL) (SR) k j) = SR b := by
      intro j b hjb
      funext k
      have hj : ¬ (j : ℕ) < ℓ := by omega
      simp only [blockMat, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ) - ℓ, by omega⟩ : Fin (n - 1 - ℓ)) = b := Fin.ext (by simp only; omega)
      rw [hb]
    have hmul : ∀ i j, (Nmat * blockMat (SL) (SR)) i j =
        (fun k => Nmat i k) ⬝ᵥ (fun k => blockMat (SL) (SR) k j) := fun i j => rfl
    have hv1 : ∀ a : Fin ℓ, ((e'.symm (Sum.inl a) : Fin (n - 1)) : ℕ) = a := fun a => by simp [e']
    have hv2 : ∀ a : Fin (n - 1 - ℓ), ((e'.symm (Sum.inr a) : Fin (n - 1)) : ℕ) = ℓ + a :=
      fun a => by simp [e']
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr1 _ a (hv1 a), hXc1 _ b (hv1 b),
        Matrix.fromBlocks_apply₁₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr1 _ a (hv1 a), hXc2 _ b (hv2 b),
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact congrFun (hASR b) _
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr2 _ a (hv2 a), hXc1 _ b (hv1 b),
        Matrix.fromBlocks_apply₂₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr2 _ a (hv2 a), hXc2 _ b (hv2 b),
        Matrix.fromBlocks_apply₂₂]
      rfl
  have hGm : 0 < Gm.det := by
    let Sm : Matrix (Fin (n - 1)) (Fin (n - 1 - ℓ)) ℝ := Matrix.of fun k b => SR b k
    have hinj : Function.Injective Sm.mulVec := by
      intro c₁ c₂ h
      have h' : ∑ b, (c₁ - c₂) b • SR b = 0 := by
        funext k
        have := congrFun h k
        simp only [Sm, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, Pi.zero_apply, mul_comm (c₁ _), mul_comm (c₂ _)]
        rw [this, sub_self]
      funext b
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hSR) _ h' b)
    have hpd := Matrix.PosDef.conjTranspose_mul_self Sm hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
    have hG : Sm.transpose * Sm = Gm := by
      ext a b
      simp only [Sm, Gm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
    rw [← hG]
    exact hpd.det_pos
  have h1 := congrArg Matrix.det hre
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul] at h1
  rw [← sign_mul, mul_comm, h1, sign_mul, sign_pos hGm, mul_one]


private theorem mfderiv_comp_eq_zero_of_constant_path (ψ : (Fin 2 → ℝ) → M) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : M → F) (C : F)
    (y : Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ) (u : Fin 2 → ℝ),
    MDifferentiableAt I 𝓘(ℝ, F) G (ψ y) → MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I ψ y →
    γ 0 = y → HasDerivAt γ u 0 → (∀ᶠ t in 𝓝 (0 : ℝ), G (ψ (γ t)) = C) →
    mfderiv I 𝓘(ℝ, F) G (ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y u) = 0 := by
  classical
  intro F _ _ G C y γ u hG hψ hγ0 hγ hC
  subst hγ0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight u) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt
  have h2 := (hG.hasMFDerivAt.comp (γ 0) hψ.hasMFDerivAt).comp 0 h1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ((G ∘ ψ) ∘ γ) 0 0 := by
    have : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun _ : ℝ => C) 0 0 := hasMFDerivAt_const _ _
    exact this.congr_of_eventuallyEq (hC.mono fun t ht => ht)
  have h4 := h2.mfderiv.symm.trans h3.mfderiv
  have h5 := congrArg (fun L : ℝ →L[ℝ] F => L 1) h4
  have h6 : ((1 : ℝ →L[ℝ] ℝ).smulRight u) 1 = u := by simp
  calc _ = (mfderiv I 𝓘(ℝ, F) G (ψ (γ 0))) ((mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ (γ 0))
        (((1 : ℝ →L[ℝ] ℝ).smulRight u) 1)) := by rw [h6]
    _ = 0 := h5


private theorem continuousOn_mfderiv_apply_tangent_family : ∀ {r : ℕ} (G : M → EuclideanSpace ℝ (Fin r)) (O : Set M), IsOpen O →
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ G O → ∀ {d : ℕ} (S : Set (Fin d → ℝ))
    (φ : (Fin d → ℝ) → M) (v : (Fin d → ℝ) → Fin n → ℝ), MapsTo φ S O →
    ContinuousOn (fun y => (⟨φ y, v y⟩ : TangentBundle I M)) S →
    ContinuousOn (fun y => mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G (φ y) (v y)) S := by
  classical
  intro r G O hO hG d S φ v hφ hv
  have h1 := hG.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  have h2 : ContinuousOn (fun y => tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M)) S :=
    h1.comp hv (fun y hy => hφ hy)
  have h3 : ContinuousOn (fun y => (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M))).2) S :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph _).continuous.comp_continuousOn h2)
  refine h3.congr fun y hy => ?_
  change _ = ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
      (tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M))).2
  rw [tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ (hφ hy))
    ((hG.contMDiffAt (hO.mem_nhds (hφ hy))).mdifferentiableAt (by simp))]
  rfl


theorem whitney_corner_frames (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ} (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp)
    (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hs₁ : D.sardSign p hq ε c hp w₁ = 1)
    (hs₂ : D.sardSign p hq ε c hp w₂ = -1)
    (Wd : D.WhitneyDisc c hp hq ε
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)))
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂))))
    (E : (Fin 2 → ℝ) → Fin (n - 1) → (Fin n → ℝ))
    (hEc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, E y j⟩ : TangentBundle I M)) whitneyHalf)
    (hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0)
    (hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y)) :
    ∃ (T : (Fin 2 → ℝ) → Fin 2 → (Fin (n - 1) → ℝ)) (SL : (Fin 2 → ℝ) → Fin ℓ → (Fin (n - 1) → ℝ))
      (SR : (Fin 2 → ℝ) → Fin (n - 1 - ℓ) → (Fin (n - 1) → ℝ)),
      IsWhitneyFrame hℓ (by omega) T SL SR ∧
      (∀ y ∈ whitneyHalf, ∀ i, frameVec E y (T y i) =
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ)) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ i,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
          (frameVec E y (SL y i)) = 0) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ i,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
          (frameVec E y (SR y i)) = 0 := by
  classical
  have iCSq : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (D.chart q hq).k)) :=
    IsBoundedSMul.continuousSMul
  have iCSp : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (D.chart p hp).k)) :=
    IsBoundedSMul.continuousSMul
  obtain ⟨hε, -, -, hrmp8, hrmq8, -, hU⟩ := id hv
  have hpab : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hqab : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hac : a ≤ c := by linarith only [hpab.1, hε, hc₁]
  have hcb : c ≤ b := by linarith only [hqab.2, hε, hc₂]
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith only [hy.1, hc₁], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  have hrmp : 2 * ε < D.rm p hp ^ 2 := by linarith only [hrmp8, hε]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith only [hrmq8, hε]
  obtain ⟨OL, hOL, hSOL, hLCs, hsubL⟩ := leftCoord_submersion hf D hq hε hrmq hac hc₂.le hUL
  obtain ⟨OR, hOR, hSOR, hRCs, hsubR⟩ := rightCoord_submersion hf D hp hε hrmp hc₁.le hcb hUR
  have hHW : ∀ y ∈ whitneyHalf, y ∈ Wd.W := fun y hy => Wd.half_subset hy
  have hψs : ∀ y ∈ Wd.W, ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) I ∞ Wd.ψ y := fun y hy =>
    Wd.smooth.contMDiffAt (Wd.isOpen_W.mem_nhds hy)
  have hψd : ∀ y ∈ Wd.W, MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y := fun y hy =>
    (hψs y hy).mdifferentiableAt (by simp)
  have hψc : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono Wd.half_subset
  have hreg : ∀ y ∈ Wd.W, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hfy := Wd.level y hy
    have hu := D.unit (Wd.ψ y) (by simp [hfy, hac, hcb])
      (fun x hx => hU _ ⟨by rw [hfy]; exact hc₁.le, by rw [hfy]; exact hc₂.le⟩ x hx)
    rw [h0] at hu
    simp at hu
  have hspanE : ∀ y ∈ whitneyHalf, ∀ v : Fin n → ℝ, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 →
      v ∈ Submodule.span ℝ (Set.range (E y)) := by
    intro y hy v hv
    let φ : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)
    have hφ0 : φ ≠ 0 := hreg y (hHW y hy)
    have hsurj : LinearMap.range (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) = ⊤ := by
      obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
        by_contra h
        exact hφ0 (ContinuousLinearMap.ext fun u => not_not.1 fun hu => h ⟨u, hu⟩)
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / φ u) • u, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
      field_simp
    have hker : Module.finrank ℝ (LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)) = n - 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hle : Submodule.span ℝ (Set.range (E y)) ≤ LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hEf y hy j
    have heq : Submodule.span ℝ (Set.range (E y)) = LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :=
      Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card (hEi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hv
  have hcoef : ∀ y ∈ whitneyHalf, ∀ v : Fin n → ℝ, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 →
      ∃ c' : Fin (n - 1) → ℝ, frameVec E y c' = v := fun y hy v hv =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspanE y hy v hv)
  have hfvinj : ∀ y ∈ whitneyHalf, ∀ c₁ c₂ : Fin (n - 1) → ℝ, frameVec E y c₁ = frameVec E y c₂ →
      c₁ = c₂ := by
    intro y hy c₁ c₂ h
    have h' : ∑ k, (c₁ - c₂) k • E y k = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    funext k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hEi y hy) _ h' k)
  have hfvadd : ∀ y c₁ c₂, frameVec E y (c₁ + c₂) = frameVec E y c₁ + frameVec E y c₂ := by
    intro y c₁ c₂
    simp only [frameVec, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hfvsmul : ∀ y (t : ℝ) c₁, frameVec E y (t • c₁) = t • frameVec E y c₁ := by
    intro y t c₁
    simp only [frameVec, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hψlev : ∀ y ∈ Wd.W, ∀ u : Fin 2 → ℝ,
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u) = 0 := by
    intro y hy u
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ f c y (fun t => y + t • u) u ((hf.contMDiffAt).mdifferentiableAt (by simp))
      (hψd y hy) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    · have hcont : Continuous (fun t : ℝ => y + t • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hW : (fun t : ℝ => y + t • u) ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by simpa using hy))
      filter_upwards [hW] with t ht
      exact Wd.level _ ht
  have hψT : ∀ u : Fin 2 → ℝ, ContinuousOn (fun y => (⟨Wd.ψ y,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u⟩ : TangentBundle I M)) whitneyHalf := by
    intro u
    have h1 := Wd.smooth.continuousOn_tangentMapWithin (by simp) Wd.isOpen_W.uniqueMDiffOn
    have h2 : Continuous (fun y : Fin 2 → ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm (y, u))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (h1.comp h2.continuousOn (fun y hy => Wd.half_subset hy)).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [tangentMapWithin_eq_tangentMap (Wd.isOpen_W.uniqueMDiffOn _ (Wd.half_subset hy))
      (hψd y (Wd.half_subset hy))]
    rfl
  have hTex : ∀ i : Fin 2, ∃ cT : (Fin 2 → ℝ) → Fin (n - 1) → ℝ, ContinuousOn cT whitneyHalf ∧
      ∀ y ∈ whitneyHalf, frameVec E y (cT y) =
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) := by
    intro i
    exact exists_continuousOn_frameCoeff hψc hEc hEi (hψT _)
      (fun y hy => hspanE y hy _ (hψlev y (hHW y hy) _))
  choose cT hcTc hcT using hTex
  let T : (Fin 2 → ℝ) → Fin 2 → (Fin (n - 1) → ℝ) := fun y i => cT i y
  have hTc : ContinuousOn T whitneyHalf := continuousOn_pi.2 fun i => hcTc i
  have hTv : ∀ y ∈ whitneyHalf, ∀ i, frameVec E y (T y i) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) := fun y hy i => hcT i y hy
  have hTlin : ∀ y ∈ whitneyHalf, ∀ u : Fin 2 → ℝ, frameVec E y (u 0 • T y 0 + u 1 • T y 1) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u := by
    intro y hy u
    have hu : u = u 0 • (Pi.single 0 1 : Fin 2 → ℝ) + u 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> simp
    rw [hfvadd, hfvsmul, hfvsmul, hTv y hy, hTv y hy]
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y
    conv_rhs => rw [hu]
    have := L.map_add (u 0 • (Pi.single 0 1 : Fin 2 → ℝ)) (u 1 • (Pi.single 1 1 : Fin 2 → ℝ))
    rw [L.map_smul, L.map_smul] at this
    exact this.symm
  have hTi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y) := by
    intro y hy
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h1 := hTlin y hy g
    rw [hg] at h1
    have h0 : frameVec E y 0 = 0 := by simp [frameVec]
    rw [h0] at h1
    have h2 : g = 0 := Wd.immersion y (hHW y hy)
      (h1.symm.trans (ContinuousLinearMap.map_zero _).symm)
    intro i
    rw [h2]
    rfl
  clear_value T
  let dG : ∀ r : ℕ, (M → EuclideanSpace ℝ (Fin r)) → M →
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun r G x => mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G x
  let Arow : ∀ r : ℕ, (M → EuclideanSpace ℝ (Fin r)) → (Fin 2 → ℝ) → Matrix (Fin r) (Fin (n - 1)) ℝ :=
    fun r G y => Matrix.of fun j k => dG r G (Wd.ψ y) (E y k) j
  have hArow : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) y (c' : Fin (n - 1) → ℝ) (j : Fin r),
      dG r G (Wd.ψ y) (frameVec E y c') j = (Arow r G y).mulVec c' j := by
    intro r G y c' j
    change EuclideanSpace.proj j (dG r G (Wd.ψ y) (∑ k, c' k • E y k)) = ∑ k, Arow r G y j k * c' k
    simp only [map_sum, map_smul, smul_eq_mul, Arow, Matrix.of_apply, mul_comm]
    rfl
  have hArowc : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) (O : Set M), IsOpen O →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ G O → ∀ S ⊆ whitneyHalf,
      MapsTo Wd.ψ S O → ContinuousOn (Arow r G) S := by
    intro r G O hO hG S hS hSO
    have h1 : ∀ k, ContinuousOn (fun y => dG r G (Wd.ψ y) (E y k)) S := fun k =>
      continuousOn_mfderiv_apply_tangent_family G O hO hG S Wd.ψ (fun y => E y k) hSO ((hEc k).mono hS)
    refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).continuous.comp_continuousOn
      (h1 k))
  clear_value Arow
  have hkerA : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) y (c' : Fin (n - 1) → ℝ),
      dG r G (Wd.ψ y) (frameVec E y c') = 0 ↔ (Arow r G y).mulVec c' = 0 := by
    intro r G y c'
    constructor
    · intro h
      funext j
      rw [← hArow, h]
      rfl
    · intro h
      refine PiLp.ext fun j => ?_
      have := hArow r G y c' j
      rw [h] at this
      exact this
  let KD : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0}
  have hKDmem : ∀ y, y ∈ KD ↔ y 0 ^ 2 ≤ 1 ∧ y 1 = 0 := by
    intro y
    simp only [KD, whitneyHalf, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨(le_add_of_nonneg_right (sq_nonneg (y 1))).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, by rw [h2]⟩, h2⟩
      rw [h2, zero_pow two_ne_zero, add_zero]
      exact h1
  have hKDh : KD ⊆ whitneyHalf := inter_subset_left
  have hKDcpt : IsCompact KD := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : KD = {y : Fin 2 → ℝ | y 0 ^ 2 ≤ 1} ∩ {y | y 1 = 0} := by
        ext y; rw [hKDmem]; rfl
      rw [this]
      exact (isClosed_le ((continuous_apply 0).pow 2) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun y hy => ?_
      rw [hKDmem] at hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      fin_cases i
      · simp only [Fin.zero_eta]
        exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact hy.1)
      · simp only [Fin.mk_one, hy.2, abs_zero]
        exact zero_le_one
  have hKDcvx : Convex ℝ KD := by
    intro x hx y hy s t hs ht hst
    rw [hKDmem] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero,
      and_true]
    have key : (s * x 0 + t * y 0) ^ 2 =
        s * x 0 ^ 2 + t * y 0 ^ 2 - s * t * (x 0 - y 0) ^ 2 := by
      have ht' : t = 1 - s := by linarith only [hst]
      subst ht'
      ring
    have h1 : s * x 0 ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left hx.1 hs
    have h2 : t * y 0 ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hy.1 ht
    rw [key]
    linarith only [h1, h2, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 0 - y 0)), hst]
  have hKDW : ∀ y ∈ KD, y ∈ Wd.W := fun y hy => hHW y (hKDh hy)
  have hKDSL : ∀ y ∈ KD, Wd.ψ y ∈ D.leftSphere q hq ε c := fun y hy =>
    (Wd.memA y (hKDW y hy)).2 hy.2
  have hLC0 : ∀ y ∈ Wd.W, y 1 = 0 → D.leftCoord q hq ε (Wd.ψ y) = 0 := fun y hy h1 =>
    ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUL (Wd.level y hy)).1
      ((Wd.memA y hy).2 h1)).1
  have hLCd : ∀ y ∈ KD, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) (Wd.ψ y) := fun y hy =>
    (hLCs.contMDiffAt (hOL.mem_nhds (hSOL (hKDSL y hy)))).mdifferentiableAt (by simp)
  let AL := Arow (n - (D.chart q hq).k) (D.leftCoord q hq ε)
  have hALc : ContinuousOn AL KD :=
    hArowc _ _ OL hOL hLCs KD hKDh fun y hy => hSOL (hKDSL y hy)
  have hALs : ∀ y ∈ KD, Function.Surjective (AL y).mulVec := by
    intro y hy w
    obtain ⟨v, hv0, hvw⟩ := (hsubL _ (hKDSL y hy)).2 (WithLp.toLp 2 w)
    obtain ⟨c', hc'⟩ := hcoef y (hKDh hy) v hv0
    refine ⟨c', funext fun j => ?_⟩
    rw [← hArow, hc']
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) => z j) hvw
  have hALT0 : ∀ y ∈ KD, (AL y).mulVec (T y 0) = 0 := by
    intro y hy
    rw [← hkerA, hTv y (hKDh hy)]
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ (D.leftCoord q hq ε) 0 y (fun t => y + t • Pi.single 0 1) _ (hLCd y hy)
      (hψd y (hKDW y hy)) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)).const_add y
    · have hcont : Continuous (fun t : ℝ => y + t • (Pi.single 0 1 : Fin 2 → ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hW : (fun t : ℝ => y + t • (Pi.single 0 1 : Fin 2 → ℝ)) ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by simpa using hKDW y hy))
      have hy1 : y 1 = 0 := hy.2
      filter_upwards [hW] with t ht
      exact hLC0 _ ht (by simp [hy1])
  have hALT1 : ∀ y ∈ KD, (AL y).mulVec (T y 1) ≠ 0 := by
    intro y hy h0
    rw [← hkerA, hTv y (hKDh hy)] at h0
    apply Wd.transA y (hKDW y hy) hy.2
    have hcomp := mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))))
      y (hLCd y hy) (hψd y (hKDW y hy))
    rw [mfderiv_eq_fderiv] at hcomp
    have h1 : fderiv ℝ (fun y => D.leftCoord q hq ε (Wd.ψ y)) y =
        fderiv ℝ (D.leftCoord q hq ε ∘ Wd.ψ) y := rfl
    rw [h1]
    exact (DFunLike.congr_fun hcomp (Pi.single 1 1)).trans h0
  let BL : (Fin 2 → ℝ) → Matrix (Fin (n - (D.chart q hq).k + 1)) (Fin (n - 1)) ℝ := fun y =>
    Matrix.of (Fin.cons (T y 0) (AL y))
  have hBLc : ContinuousOn BL KD := by
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (continuousOn_pi.1 hTc 0).mono hKDh
    · exact continuousOn_pi.1 hALc j
  have hT0ne : ∀ y ∈ whitneyHalf, T y 0 ≠ 0 := fun y hy => (hTi y hy).ne_zero 0
  have hBLs : ∀ y ∈ KD, Function.Surjective (BL y).mulVec := by
    intro y hy w
    obtain ⟨c', hc'⟩ := hALs y hy (Fin.tail w)
    have hTT : T y 0 ⬝ᵥ T y 0 ≠ 0 := fun h => hT0ne y (hKDh hy) (dotProduct_self_eq_zero.1 h)
    refine ⟨c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change T y 0 ⬝ᵥ _ = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hTT]
      ring
    · have h1 : (BL y).mulVec (c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0) j.succ =
          (AL y).mulVec (c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0) j := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hALT0 y hy, smul_zero, add_zero, hc']
      rfl
  obtain ⟨FL, hFLc, hFL⟩ := exists_continuous_kernel_frame (s := (D.chart q hq).k - 1 - 1) KD hKDcpt hKDcvx BL hBLc hBLs
    (by omega)
  have hFLT : ∀ y ∈ KD, ∀ i, T y 0 ⬝ᵥ FL y i = 0 := by
    intro y hy i
    exact congrFun ((hFL y hy).2 i) 0
  have hFLA : ∀ y ∈ KD, ∀ i, (AL y).mulVec (FL y i) = 0 := by
    intro y hy i
    funext j
    exact congrFun ((hFL y hy).2 i) j.succ
  let SL : (Fin 2 → ℝ) → Fin ℓ → (Fin (n - 1) → ℝ) := fun y i =>
    if h : (i : ℕ) = 0 then T y 0 else FL y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have hSLdef : ∀ y (i : Fin ℓ), SL y i =
      if h : (i : ℕ) = 0 then T y 0 else FL y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
    fun y i => rfl
  have hSLc : ContinuousOn SL KD := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : (i : ℕ) = 0
    · simp only [hSLdef, h, ↓reduceDIte]
      exact (continuousOn_pi.1 hTc 0).mono hKDh
    · simp only [hSLdef, h, ↓reduceDIte]
      exact continuousOn_pi.1 hFLc _
  have hSLA : ∀ y ∈ KD, ∀ i, (AL y).mulVec (SL y i) = 0 := by
    intro y hy i
    by_cases h : (i : ℕ) = 0
    · simp only [hSLdef, h, ↓reduceDIte]
      exact hALT0 y hy
    · simp only [hSLdef, h, ↓reduceDIte]
      exact hFLA y hy _
  have hindL : ∀ y ∈ KD, LinearIndependent ℝ
      (Fin.cons (T y 1) (SL y) : Fin (ℓ + 1) → Fin (n - 1) → ℝ) := fun y hy =>
    linearIndependent_finCons_of_kernel_and_orthogonal (m' := (D.chart q hq).k - 1 - 1) (by omega) (AL y) (T y 1) (T y 0) (FL y) (SL y)
      (hSLdef y) (hALT1 y hy) (hALT0 y hy) (hFLA y hy) (hT0ne y (hKDh hy)) (hFLT y hy)
      (hFL y hy).1
  clear_value SL BL
  let KA : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
  have hKAh : KA ⊆ whitneyHalf := inter_subset_left
  have hKAW : ∀ y ∈ KA, y ∈ Wd.W := fun y hy => hHW y (hKAh hy)
  have hKASR : ∀ y ∈ KA, Wd.ψ y ∈ D.rightSphere p hp ε c := fun y hy =>
    (Wd.memB y (hKAW y hy)).2 hy.2
  have hRC0 : ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → D.rightCoord p hp ε (Wd.ψ y) = 0 :=
    fun y hy h1 => ((mem_rightSphere_iff_coord hf D hp hε hrmp hc₁.le hcb hUR
      (Wd.level y hy)).1 ((Wd.memB y hy).2 h1)).1
  have hRCd : ∀ y ∈ KA, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) (Wd.ψ y) := fun y hy =>
    (hRCs.contMDiffAt (hOR.mem_nhds (hSOR (hKASR y hy)))).mdifferentiableAt (by simp)
  let AR := Arow (D.chart p hp).k (D.rightCoord p hp ε)
  have hARc : ContinuousOn AR KA :=
    hArowc _ _ OR hOR hRCs KA hKAh fun y hy => hSOR (hKASR y hy)
  have hARs : ∀ y ∈ KA, Function.Surjective (AR y).mulVec := by
    intro y hy w
    obtain ⟨v, hv0, hvw⟩ := (hsubR _ (hKASR y hy)).2 (WithLp.toLp 2 w)
    obtain ⟨c', hc'⟩ := hcoef y (hKAh hy) v hv0
    refine ⟨c', funext fun j => ?_⟩
    rw [← hArow, hc']
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (D.chart p hp).k) => z j) hvw
  let hd : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) := fun y => (-(y 1)) • T y 0 + y 0 • T y 1
  let rad : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) := fun y => y 0 • T y 0 + y 1 • T y 1
  have hARhd : ∀ y ∈ KA, (AR y).mulVec (hd y) = 0 := by
    intro y hy
    have hu : hd y = (![-(y 1), y 0] : Fin 2 → ℝ) 0 • T y 0 + (![-(y 1), y 0] : Fin 2 → ℝ) 1 • T y 1 := by
      simp [hd]
    rw [← hkerA, hu, hTlin y (hKAh hy)]
    let γ : ℝ → Fin 2 → ℝ := fun t => ![y 0 * Real.cos t - y 1 * Real.sin t,
      y 0 * Real.sin t + y 1 * Real.cos t]
    have hγc : Continuous γ := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
      · simp only [γ, Fin.mk_one, Matrix.cons_val_one]; fun_prop
    have hγ0 : γ 0 = y := by
      funext i
      fin_cases i <;> simp [γ]
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ (D.rightCoord p hp ε) 0 y γ _ (hRCd y hy) (hψd y (hKAW y hy)) hγ0 ?_ ?_
    · refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]
        have h1 := ((Real.hasDerivAt_cos 0).const_mul (y 0)).sub ((Real.hasDerivAt_sin 0).const_mul (y 1))
        convert h1 using 1
        simp
      · simp only [γ, Fin.mk_one, Matrix.cons_val_one]
        have h1 := ((Real.hasDerivAt_sin 0).const_mul (y 0)).add ((Real.hasDerivAt_cos 0).const_mul (y 1))
        convert h1 using 1 <;> first | rfl | simp
    · have hW : γ ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hγc.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by rw [hγ0]; exact hKAW y hy))
      have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
      filter_upwards [hW] with t ht
      refine hRC0 _ ht ?_
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      have := Real.sin_sq_add_cos_sq t
      linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hy1 + this
  have hARrad : ∀ y ∈ KA, (AR y).mulVec (rad y) ≠ 0 := by
    intro y hy h0
    rw [← hkerA] at h0
    have hrad : rad y = y 0 • T y 0 + y 1 • T y 1 := rfl
    rw [hrad, hTlin y (hKAh hy)] at h0
    apply Wd.transB y (hKAW y hy) hy.2
    have hcomp := mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)))
      y (hRCd y hy) (hψd y (hKAW y hy))
    rw [mfderiv_eq_fderiv] at hcomp
    have h1 : fderiv ℝ (fun y => D.rightCoord p hp ε (Wd.ψ y)) y =
        fderiv ℝ (D.rightCoord p hp ε ∘ Wd.ψ) y := rfl
    rw [h1]
    exact (DFunLike.congr_fun hcomp y).trans h0
  have hhdne : ∀ y ∈ KA, hd y ≠ 0 := by
    intro y hy h0
    have h1 := Fintype.linearIndependent_iff.1 (hTi y (hKAh hy)) ![-(y 1), y 0]
      (by rw [Fin.sum_univ_two]; simpa [hd] using h0)
    have h2 := h1 0
    have h3 := h1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h2 h3
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
    rw [h2, h3] at hy1
    norm_num at hy1
  have hhdc : ContinuousOn hd KA := by
    have h0 := (continuousOn_pi.1 hTc 0).mono hKAh
    have h1 := (continuousOn_pi.1 hTc 1).mono hKAh
    exact ((continuous_apply 1).continuousOn.neg.smul h0).add ((continuous_apply 0).continuousOn.smul h1)
  let KΘ : Set (Fin 1 → ℝ) := Icc (fun _ => 0) (fun _ => Real.pi)
  have hKΘmem : ∀ t : Fin 1 → ℝ, t ∈ KΘ ↔ t 0 ∈ Icc (0 : ℝ) Real.pi := by
    intro t
    simp only [KΘ, mem_Icc, Pi.le_def, Fin.forall_fin_one]
  let ζ : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun t => ![Real.cos (t 0), Real.sin (t 0)]
  have hζc : Continuous ζ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [ζ, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
    · simp only [ζ, Fin.mk_one, Matrix.cons_val_one]; fun_prop
  have hζKA : MapsTo ζ KΘ KA := by
    intro t ht
    rw [hKΘmem] at ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sq_add_sin_sq]
    · simp only [ζ, Matrix.cons_val_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    · change (ζ t) 0 ^ 2 + (ζ t) 1 ^ 2 = 1
      simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sq_add_sin_sq]
  let ϑ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun y _ => Real.arccos (y 0)
  have hϑc : Continuous ϑ := continuous_pi fun _ => Real.continuous_arccos.comp (continuous_apply 0)
  have hϑK : MapsTo ϑ KA KΘ := fun y _ =>
    (hKΘmem _).2 ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hζϑ : ∀ y ∈ KA, ζ (ϑ y) = y := by
    intro y hy
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
    have hy2 : 0 ≤ y 1 := hy.1.2
    have hle : -1 ≤ y 0 ∧ y 0 ≤ 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith only [sq_nonneg (y 1), hy1]))
    funext i
    fin_cases i
    · simp only [ζ, ϑ, Fin.zero_eta, Matrix.cons_val_zero]
      exact Real.cos_arccos hle.1 hle.2
    · simp only [ζ, ϑ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_arccos, show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith only [hy1], Real.sqrt_sq hy2]
  have hζdef : ∀ t, ζ t = ![Real.cos (t 0), Real.sin (t 0)] := fun t => rfl
  clear_value ζ ϑ
  let BR : (Fin 1 → ℝ) → Matrix (Fin ((D.chart p hp).k + 1)) (Fin (n - 1)) ℝ := fun t =>
    Matrix.of (Fin.cons (hd (ζ t)) (AR (ζ t)))
  have hBRc : ContinuousOn BR KΘ := by
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hhdc.comp hζc.continuousOn hζKA
    · exact (continuousOn_pi.1 hARc j).comp hζc.continuousOn hζKA
  have hBRs : ∀ t ∈ KΘ, Function.Surjective (BR t).mulVec := by
    intro t ht w
    let y := ζ t
    have hyKA : y ∈ KA := hζKA ht
    obtain ⟨c', hc'⟩ := hARs y hyKA (Fin.tail w)
    have hTT : hd y ⬝ᵥ hd y ≠ 0 := fun h => hhdne y hyKA (dotProduct_self_eq_zero.1 h)
    refine ⟨c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change hd y ⬝ᵥ _ = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hTT]
      ring
    · have h1 : (BR t).mulVec (c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y) j.succ =
          (AR y).mulVec (c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y) j := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hARhd y hyKA, smul_zero, add_zero, hc']
      rfl
  have hKΘcpt : IsCompact KΘ := isCompact_Icc
  have hKΘcvx : Convex ℝ KΘ := convex_Icc _ _
  obtain ⟨FR, hFRc, hFR⟩ := exists_continuous_kernel_frame (s := n - 1 - ℓ - 1) KΘ hKΘcpt hKΘcvx BR hBRc hBRs (by omega)
  have hBRϑ : ∀ y ∈ KA, BR (ϑ y) = Matrix.of (Fin.cons (hd y) (AR y)) := by
    intro y hy
    simp only [BR, hζϑ y hy]
  have hFRT : ∀ y ∈ KA, ∀ i, hd y ⬝ᵥ FR (ϑ y) i = 0 := by
    intro y hy i
    have := congrFun ((hFR (ϑ y) (hϑK hy)).2 i) 0
    rw [hBRϑ y hy] at this
    exact this
  have hFRA : ∀ y ∈ KA, ∀ i, (AR y).mulVec (FR (ϑ y) i) = 0 := by
    intro y hy i
    funext j
    have := congrFun ((hFR (ϑ y) (hϑK hy)).2 i) j.succ
    rw [hBRϑ y hy] at this
    exact this
  let SR : (Fin 2 → ℝ) → Fin (n - 1 - ℓ) → (Fin (n - 1) → ℝ) := fun y i =>
    if h : (i : ℕ) = 0 then hd y else FR (ϑ y) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have hSRdef : ∀ y (i : Fin (n - 1 - ℓ)), SR y i =
      if h : (i : ℕ) = 0 then hd y else FR (ϑ y) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
    fun y i => rfl
  have hSRc : ContinuousOn SR KA := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : (i : ℕ) = 0
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hhdc
    · simp only [hSRdef, h, ↓reduceDIte]
      exact (continuousOn_pi.1 hFRc _).comp hϑc.continuousOn hϑK
  have hSRA : ∀ y ∈ KA, ∀ i, (AR y).mulVec (SR y i) = 0 := by
    intro y hy i
    by_cases h : (i : ℕ) = 0
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hARhd y hy
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hFRA y hy _
  have hindR : ∀ y ∈ KA, LinearIndependent ℝ
      (Fin.cons (rad y) (SR y) : Fin (n - 1 - ℓ + 1) → Fin (n - 1) → ℝ) := fun y hy =>
    linearIndependent_finCons_of_kernel_and_orthogonal (m' := n - 1 - ℓ - 1) (by omega) (AR y) (rad y) (hd y) (FR (ϑ y)) (SR y)
      (hSRdef y) (hARrad y hy) (hARhd y hy) (hFRA y hy) (hhdne y hy) (hFRT y hy)
      (hFR (ϑ y) (hϑK hy)).1
  clear_value SR BR
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 :=
    hrmq.le.trans (pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2)
  let Sg : (Fin (D.chart q hq).k → ℝ) → M := fun w =>
    D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))
  have hSgs : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞ Sg w := by
    intro w hw
    have hsp : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        ((D.chart q hq).sphereParam ε) w :=
      contMDiffAt_iff_contDiffAt.2 ((D.chart q hq).contDiffAt_sphereParam ε hw)
    have hχq : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ (D.chart q hq).χ ((D.chart q hq).sphereParam ε w) :=
      (D.chart q hq).contMDiffAt_chart
        ((D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw))
    exact ((D.contMDiff_flow (f q - ε - c)).contMDiffAt).comp w (hχq.comp w hsp)
  have hFT := D.flow_level_transport hf (c' := c) (c := f q - ε) hac hc₂.le
    (by linarith only [hqab.2, hε]) hUL
  have hSgf : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → f (Sg w) = c := fun w hw =>
    (hFT.1 _ ((D.chart q hq).f_chart_of_mem_leftModelSphere hRq
      ((D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw))).1
  have hflow1 : ∀ x, D.flow (c - (f q - ε)) (D.flow (f q - ε - c) x) = x := fun x => by
    rw [← D.flow_add, show f q - ε - c + (c - (f q - ε)) = 0 by ring, D.flow_zero]
  have hflow2 : ∀ x, D.flow (f q - ε - c) (D.flow (c - (f q - ε)) x) = x := fun x => by
    rw [← D.flow_add, show c - (f q - ε) + (f q - ε - c) = 0 by ring, D.flow_zero]
  have hSgSL : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w ∈ D.leftSphere q hq ε c := by
    intro w hw
    rw [D.mem_leftSphere_iff, hflow1]
    exact ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩
  have hSgLC : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → D.leftCoord q hq ε (Sg w) = 0 :=
    fun w hw => ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUL (hSgf w hw)).1
      (hSgSL w hw)).1
  let Lq : M → EuclideanSpace ℝ (Fin (D.chart q hq).k) := fun z =>
    ModelField.negPartL (D.chart q hq).hk ((D.chart q hq).χ.symm (D.flow (c - (f q - ε)) z))
  have hLqSg : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      Lq (Sg w) = (Real.sqrt (2 * ε) / ‖(D.chart q hq).toE w‖) • (D.chart q hq).toE w := by
    intro w hw
    simp only [Lq, Sg, hflow1, ModelField.negPartL_apply]
    rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw))]
    exact (D.chart q hq).negPart_sphereParam ε w
  let OLq : Set M := D.flow (c - (f q - ε)) ⁻¹'
    ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')
  have hOLqo : IsOpen OLq := (D.chart q hq).isOpen_image_ball.preimage (D.continuous_flow _)
  have hLqs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) ∞ Lq OLq :=
    (ModelField.negPartL (D.chart q hq).hk).contMDiff.comp_contMDiffOn
      ((D.chart q hq).hχsymm.comp (D.contMDiff_flow _).contMDiffOn fun x hx => hx)
  have hSLOLq : ∀ x ∈ D.leftSphere q hq ε c, x ∈ OLq := by
    intro x hx
    rw [D.mem_leftSphere_iff] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, (D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq hz), hzx⟩
  have hLqinv : ∀ x ∈ D.leftSphere q hq ε c,
      (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (Lq x) ≠ 0 ∧
        Sg ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (Lq x)) = x := by
    intro x hx
    rw [D.mem_leftSphere_iff] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hzs : z ∈ (D.chart q hq).χ.source := (D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq hz)
    have hL : Lq x = negPart (D.chart q hq).hk z := by
      simp only [Lq, ModelField.negPartL_apply]
      rw [← hzx, (D.chart q hq).χ.left_inv hzs]
    obtain ⟨h1, h2⟩ := (D.chart q hq).sphereParam_of_mem hε hz
    refine ⟨by rw [hL]; exact h1, ?_⟩
    simp only [Sg]
    rw [hL, h2, hzx, hflow2]
  clear_value Lq
  have hSLi : ∀ y ∈ KD, LinearIndependent ℝ (SL y) := fun y hy => by
    have h := (hindL y hy).comp Fin.succ (Fin.succ_injective _)
    simpa using h
  have hkerSL : ∀ y ∈ KD, ∀ c' : Fin (n - 1) → ℝ, (AL y).mulVec c' = 0 →
      c' ∈ Submodule.span ℝ (Set.range (SL y)) := by
    intro y hy c' hc'
    have hle : Submodule.span ℝ (Set.range (SL y)) ≤ LinearMap.ker (Matrix.mulVecLin (AL y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hSLA y hy i
    have hker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (AL y))) = ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (AL y))
      have htop : LinearMap.range (Matrix.mulVecLin (AL y)) = ⊤ :=
        LinearMap.range_eq_top.2 (hALs y hy)
      rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card (hSLi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hc'
  let FV : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := fun y =>
    Fintype.linearCombination ℝ (E y)
  have hFV : ∀ y c', FV y c' = frameVec E y c' := fun y c' => by
    simp only [FV, Fintype.linearCombination_apply, frameVec]
  clear_value FV
  have hconst : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : M → F) (C : F)
      (w : Fin (D.chart q hq).k → ℝ), MDifferentiableAt I 𝓘(ℝ, F) G (Sg w) →
      MDifferentiableAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w →
      (∀ᶠ w' in 𝓝 w, G (Sg w') = C) → ∀ u,
      mfderiv I 𝓘(ℝ, F) G (Sg w) (mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w u) = 0 := by
    intro F _ _ G C w hG hS hC u
    have h2 := hG.hasMFDerivAt.comp w hS.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, F) (G ∘ Sg) w 0 := by
      have : HasMFDerivAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, F) (fun _ => C) w 0 :=
        hasMFDerivAt_const _ _
      exact this.congr_of_eventuallyEq (hC.mono fun t ht => ht)
    have h4 := h2.mfderiv.symm.trans h3.mfderiv
    exact congrArg (fun L => L u) h4
  let eqv := EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ
  have hinner : ∀ u u' : Fin (D.chart q hq).k → ℝ, inner ℝ (eqv.symm u) (eqv.symm u') = u ⬝ᵥ u' := by
    intro u u'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_comm]
    rfl
  have hU7 : ∀ y ∈ KD, ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w = Wd.ψ y →
      ∃ u : Fin ℓ → (Fin (D.chart q hq).k → ℝ), (∀ j, w ⬝ᵥ u j = 0) ∧ LinearIndependent ℝ u ∧
        (∀ j, mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w (u j) = frameVec E y (SL y j)) ∧
        (∀ j, dG _ Lq (Wd.ψ y) (frameVec E y (SL y j)) =
          (Real.sqrt (2 * ε) / ‖eqv.symm w‖) • eqv.symm (u j)) := by
    intro y hy w hw hSgw
    have hxSL : Wd.ψ y ∈ D.leftSphere q hq ε c := hKDSL y hy
    have hSgd : MDifferentiableAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w :=
      (hSgs w hw).mdifferentiableAt (by simp)
    have hLqd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) Lq (Sg w) := by
      rw [hSgw]
      exact (hLqs.contMDiffAt (hOLqo.mem_nhds (hSLOLq _ hxSL))).mdifferentiableAt (by simp)
    have hnhds : ∀ᶠ w' in 𝓝 w, w' ≠ 0 := isOpen_ne.mem_nhds hw
    let dSg : (Fin (D.chart q hq).k → ℝ) →L[ℝ] (Fin n → ℝ) :=
      mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w
    have hew : eqv.symm w ≠ 0 := (D.chart q hq).toE_ne_zero hw
    have hnw : ‖eqv.symm w‖ ≠ 0 := norm_ne_zero_iff.2 hew
    have hnd : DifferentiableAt ℝ (fun w' : Fin (D.chart q hq).k → ℝ => ‖eqv.symm w'‖) w :=
      (eqv.symm.differentiableAt).norm ℝ hew
    have hgd : DifferentiableAt ℝ
        (fun w' : Fin (D.chart q hq).k → ℝ => Real.sqrt (2 * ε) * ‖eqv.symm w'‖⁻¹) w :=
      (hnd.fun_inv hnw).const_mul _
    let g : (Fin (D.chart q hq).k → ℝ) → ℝ := fun w' => Real.sqrt (2 * ε) * ‖eqv.symm w'‖⁻¹
    let N : (Fin (D.chart q hq).k → ℝ) → EuclideanSpace ℝ (Fin (D.chart q hq).k) :=
      fun w' => g w' • eqv.symm w'
    have hNd : HasFDerivAt N (g w • (eqv.symm : (Fin (D.chart q hq).k → ℝ) →L[ℝ] _) +
        (fderiv ℝ g w).smulRight (eqv.symm w)) w :=
      hgd.hasFDerivAt.smul eqv.symm.hasFDerivAt
    have hsq : ∀ w' : Fin (D.chart q hq).k → ℝ, w' ≠ 0 → ‖N w'‖ ^ 2 = 2 * ε := by
      intro w' hw'
      have hn' : ‖eqv.symm w'‖ ≠ 0 := norm_ne_zero_iff.2 ((D.chart q hq).toE_ne_zero hw')
      simp only [N, g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (mul_pos two_pos hε).le]
      field_simp
    have hD : ∀ u, w ⬝ᵥ u = 0 → fderiv ℝ N w u = g w • eqv.symm u := by
      intro u hu
      have h1 := hNd.norm_sq
      have h2 : HasFDerivAt (fun w' => ‖N w'‖ ^ 2) (0 : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ) w :=
        (hasFDerivAt_const (2 * ε) w).congr_of_eventuallyEq (hnhds.mono fun w' hw' => hsq w' hw')
      have h3 := congrArg (fun L : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ => L u) (h1.unique h2)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        zero_apply, two_smul, ContinuousLinearEquiv.coe_coe] at h3
      rw [hNd.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe]
      have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
      have hg0 : g w ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε)) (inv_ne_zero hnw)
      have h4 : g w * (g w * (w ⬝ᵥ u) + fderiv ℝ g w u * (w ⬝ᵥ w)) = 0 := by
        have h5 : inner ℝ (N w) (g w • eqv.symm u + fderiv ℝ g w u • eqv.symm w) =
            g w * (g w * (w ⬝ᵥ u) + fderiv ℝ g w u * (w ⬝ᵥ w)) := by
          simp only [N, inner_add_right, inner_smul_left, inner_smul_right, hinner,
            RCLike.conj_to_real]
          ring
        rw [← h5]
        linarith only [h3]
      rw [hu, mul_zero, zero_add] at h4
      have hβ : fderiv ℝ g w u = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h hg0
        · rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h hww
      rw [hβ, zero_smul, add_zero]
    have hLqSgN : Lq ∘ Sg =ᶠ[𝓝 w] N := hnhds.mono fun w' hw' => by
      change Lq (Sg w') = N w'
      rw [hLqSg w' hw', div_eq_mul_inv]
      rfl
    have hchain : ∀ u, dG _ Lq (Sg w) (dSg u) = fderiv ℝ N w u := by
      intro u
      have hA := (hLqd.hasMFDerivAt.comp w hSgd.hasMFDerivAt).mfderiv
      have hB := ((hasMFDerivAt_iff_hasFDerivAt.2 hNd).congr_of_eventuallyEq hLqSgN).mfderiv
      rw [hNd.fderiv]
      exact congrArg (fun L => L u) (hA.symm.trans hB)
    have hdSgf : ∀ u, mfderiv I 𝓘(ℝ, ℝ) f (Sg w) (dSg u) = 0 :=
      hconst f c w (hf.mdifferentiableAt (by simp)) hSgd (hnhds.mono fun w' hw' => hSgf w' hw')
    have hLCd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (Sg w) := by rw [hSgw]; exact hLCd y hy
    have hdSgL : ∀ u, dG _ (D.leftCoord q hq ε) (Sg w) (dSg u) = 0 :=
      hconst (D.leftCoord q hq ε) 0 w hLCd' hSgd (hnhds.mono fun w' hw' => hSgLC w' hw')
    let v : Fin ℓ → (Fin n → ℝ) := fun j => frameVec E y (SL y j)
    have hdSgsp : ∀ u, dSg u ∈ Submodule.span ℝ (Set.range v) := by
      intro u
      obtain ⟨c', hc'⟩ := hcoef y (hKDh hy) (dSg u) (by rw [← hSgw]; exact hdSgf u)
      have hA : (AL y).mulVec c' = 0 := by
        rw [← hkerA, hc', ← hSgw]
        exact hdSgL u
      have h1 := Submodule.mem_map_of_mem (f := FV y) (hkerSL y hy c' hA)
      rw [Submodule.map_span, ← Set.range_comp, hFV] at h1
      have hv : (FV y) ∘ (SL y) = v := funext fun j => hFV y _
      rw [hv] at h1
      rw [← hc']
      exact h1
    let φw : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => w ⬝ᵥ u
        map_add' := dotProduct_add _
        map_smul' := fun t u => by simp [dotProduct_smul] }
    have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
    have hperp : Module.finrank ℝ (LinearMap.ker φw) = ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker φw
      have htop : LinearMap.range φw = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro r
        refine ⟨(r / (w ⬝ᵥ w)) • w, ?_⟩
        change w ⬝ᵥ ((r / (w ⬝ᵥ w)) • w) = r
        rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hww]
      rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hvi : LinearIndependent ℝ v := by
      have hker : LinearMap.ker (FV y) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro c' hc'
        have := hfvinj y (hKDh hy) c' 0 (by rw [← hFV, ← hFV, hc', map_zero])
        exact this
      have h := (hSLi y hy).map' (FV y) hker
      have hv : (FV y) ∘ (SL y) = v := funext fun j => hFV y _
      rwa [hv] at h
    have hVr : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = ℓ := by
      rw [finrank_span_eq_card hvi, Fintype.card_fin]
    let gm : LinearMap.ker φw →ₗ[ℝ] Submodule.span ℝ (Set.range v) :=
      LinearMap.codRestrict _ ((dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ)).domRestrict
        (LinearMap.ker φw)) fun u => hdSgsp u
    have hgm : Function.Injective gm := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 : dSg u = 0 := congrArg Subtype.val hu
      have h2 := hchain u
      rw [h1, map_zero, hD u u.2] at h2
      have h3 : eqv.symm u = 0 := by
        rcases smul_eq_zero.1 h2.symm with h | h
        · exact absurd h (mul_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε)) (inv_ne_zero hnw))
        · exact h
      exact Subtype.ext (eqv.symm.map_eq_zero_iff.1 h3)
    have hgs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hperp, hVr])).1 hgm
    choose uu huu using fun j => hgs ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hdu : ∀ j, dSg (uu j) = v j := fun j => congrArg Subtype.val (huu j)
    refine ⟨fun j => (uu j : Fin (D.chart q hq).k → ℝ), fun j => (uu j).2, ?_, hdu, fun j => ?_⟩
    · apply LinearIndependent.of_comp (dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      have h : (dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘
          (fun j => (uu j : Fin (D.chart q hq).k → ℝ)) = v := funext fun j => hdu j
      rw [h]
      exact hvi
    · have h := hchain (uu j)
      rw [hdu j, hD _ (uu j).2, hSgw] at h
      rw [h, div_eq_mul_inv]
  let ALq := Arow (D.chart q hq).k Lq
  have hALqc : ContinuousOn ALq KD :=
    hArowc _ _ OLq hOLqo hLqs KD hKDh fun y hy => hSLOLq _ (hKDSL y hy)
  let Umat : (Fin (D.chart q hq).k → ℝ) → (Fin ℓ → Fin (D.chart q hq).k → ℝ) →
      Matrix (Fin (D.chart q hq).k) (Fin (D.chart q hq).k) ℝ := fun w u =>
    Matrix.of fun i j => if h : (j : ℕ) = 0 then w i else u ⟨(j : ℕ) - 1, by omega⟩ i
  let Omat : (Fin 2 → ℝ) → Matrix (Fin (D.chart q hq).k) (Fin (D.chart q hq).k) ℝ := fun y =>
    Matrix.of fun i j => if h : (j : ℕ) = 0 then Lq (Wd.ψ y) i else
      (ALq y).mulVec (SL y ⟨(j : ℕ) - 1, by omega⟩) i
  have hUdet : ∀ (w : Fin (D.chart q hq).k → ℝ) (u : Fin ℓ → Fin (D.chart q hq).k → ℝ),
      w ≠ 0 → (∀ j, w ⬝ᵥ u j = 0) → LinearIndependent ℝ u → (Umat w u).det ≠ 0 := by
    intro w u hw hwu hu
    have hcols : LinearIndependent ℝ (Umat w u).col :=
      linearIndependent_of_orthogonal_cons (m' := ℓ) hkq w u (Umat w u).col (fun i => by
        funext k
        by_cases h : (i : ℕ) = 0 <;> simp [Umat, h]) hw hwu hu
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)
      |>.ne_zero
  have hOU : ∀ y ∈ KD, ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w = Wd.ψ y →
      ∃ u : Fin ℓ → (Fin (D.chart q hq).k → ℝ), (∀ j, w ⬝ᵥ u j = 0) ∧ LinearIndependent ℝ u ∧
        (∀ j, mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w (u j) = frameVec E y (SL y j)) ∧
        Omat y = (Real.sqrt (2 * ε) / ‖eqv.symm w‖) • Umat w u := by
    intro y hy w hw hSgw
    obtain ⟨u, hwu, hu, hdu, hdL⟩ := hU7 y hy w hw hSgw
    refine ⟨u, hwu, hu, hdu, ?_⟩
    ext i j
    simp only [Omat, Umat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ↓reduceDIte]
      rw [← hSgw, hLqSg w hw]
      rfl
    · simp only [hj, ↓reduceDIte]
      rw [← hArow, hdL]
      rfl
  have hOdet : ∀ y ∈ KD, (Omat y).det ≠ 0 := by
    intro y hy
    obtain ⟨hw0, hSgw⟩ := hLqinv _ (hKDSL y hy)
    obtain ⟨u, hwu, hu, -, hO⟩ := hOU y hy _ hw0 hSgw
    rw [hO, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε))
      (norm_ne_zero_iff.2 ((D.chart q hq).toE_ne_zero hw0)))) (hUdet _ _ hw0 hwu hu)
  have hOc : ContinuousOn (fun y => (Omat y).det) KD := by
    have hLqψ : ContinuousOn (fun y => Lq (Wd.ψ y)) KD :=
      hLqs.continuousOn.comp (hψc.mono hKDh) fun y hy => hSLOLq _ (hKDSL y hy)
    have hmv : ∀ j : Fin ℓ, ContinuousOn (fun y => (ALq y).mulVec (SL y j)) KD := by
      intro j
      refine continuousOn_pi.2 fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun k _ =>
        (continuousOn_pi.1 (continuousOn_pi.1 hALqc i) k).mul
          (continuousOn_pi.1 (continuousOn_pi.1 hSLc j) k)
    refine (continuous_id.matrix_det).comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) = 0
    · simp only [Matrix.of_apply, hj, ↓reduceDIte]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (D.chart q hq).k) →L[ℝ] ℝ).continuous
        |>.comp_continuousOn hLqψ
    · simp only [Matrix.of_apply, hj, ↓reduceDIte]
      exact (continuous_apply i).comp_continuousOn (hmv _)
  have hy₁KD : (![-1, 0] : Fin 2 → ℝ) ∈ KD := (hKDmem _).2 ⟨by norm_num, rfl⟩
  have hy₂KD : (![1, 0] : Fin 2 → ℝ) ∈ KD := (hKDmem _).2 ⟨by norm_num, rfl⟩
  have hOsgn : SignType.sign (Omat ![-1, 0]).det = SignType.sign (Omat ![1, 0]).det := by
    have hmaps : ∀ t ∈ Icc (-1 : ℝ) 1, (![t, 0] : Fin 2 → ℝ) ∈ KD := fun t ht =>
      (hKDmem _).2 ⟨(sq_le_one_iff_abs_le_one _).2 (abs_le.2 ht), rfl⟩
    have hct : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    exact sign_eq_of_continuousOn_nonzero (fun t => (Omat ![t, 0]).det) (-1) 1 (by norm_num)
      (hOc.comp hct.continuousOn hmaps) fun t ht => hOdet _ (hmaps t ht)
  let Qm : (Fin 2 → ℝ) → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun y =>
    Matrix.of fun a b => (AR y).mulVec (SL y b) (Fin.cast hkp.symm a)
  have hlin : ∀ (φ : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ) (v' : Fin (D.chart q hq).k → ℝ),
      ∑ k, φ (Pi.single k 1) * v' k = φ v' := by
    intro φ v'
    conv_rhs => rw [← Finset.univ_sum_single v']
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single k (v' k) : Fin (D.chart q hq).k → ℝ) = v' k • Pi.single k 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], φ.map_smul, smul_eq_mul, mul_comm]
  have hcorner : ∀ (y : Fin 2 → ℝ) (w : Fin (D.chart q hq).k → ℝ), y ∈ KD → y ∈ KA →
      w ∈ D.sardZeros p hq ε c hp → Sg w = Wd.ψ y →
      SignType.sign (Omat y).det *
        SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w).det =
        SignType.sign (Qm y).det := by
    intro y w hyD hyA hwZ hSgw
    obtain ⟨⟨hw0, hland⟩, -, hzero⟩ := hwZ
    have hw0' : w ≠ 0 := hw0
    obtain ⟨u, hwu, hu, hdu, hO⟩ := hOU y hyD w hw0' hSgw
    have hland' : D.landing p hq ε c ε w ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      (D.chart p hp).image_lt_subset_image_ball (D.chart p hp).hRR'.le hland
    let X : (Fin (D.chart q hq).k → ℝ) → (Fin n → ℝ) :=
      fun w => (D.chart p hp).χ.symm (D.landing p hq ε c ε w)
    have hXd : DifferentiableAt ℝ X w := by
      have c3 := ((D.contMDiff_flow (c - (f p + ε))).contMDiffAt).comp w (hSgs w hw0')
      have c4 := ((D.chart p hp).contMDiffAt_symm hland').comp w c3
      exact (contMDiffAt_iff_contDiffAt.1 c4).differentiableAt (by simp)
    have hv0 : posPart (D.chart p hp).hk (X w) ≠ 0 := by
      apply ModelField.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := f p)
      have hland2 : D.landing p hq ε c ε w ∈
          (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).R} :=
        image_mono (fun y (hy : morseNorm n y < (D.chart p hp).R) => le_of_lt hy) hland
      rw [← (D.chart p hp).f_eq_nf_symm hland2,
        GradientLikeStrip.f_landing hp hf hε hε hRq hc₁.le hc₂.le hU hw0']
      linarith only [hε]
    have hn0 : negPart (D.chart p hp).hk (X w) = 0 :=
      (ModelField.scaledNegativePart_eq_zero_iff (D.chart p hp).hk hv0).1 hzero
    have hS : HasFDerivAt (D.sardMap p hq ε c ε hp)
        (‖posPart (D.chart p hp).hk (X w)‖ •
          ((ModelField.negPartL (D.chart p hp).hk).comp (fderiv ℝ X w))) w := by
      have h1 := (ModelField.hasFDerivAt_scaledNegativePart (D.chart p hp).hk hv0).comp w hXd.hasFDerivAt
      refine h1.congr_fderiv ?_
      ext1 v'
      simp [ModelField.scaledNegativePartDeriv_apply, hn0]
    have hSray : fderiv ℝ (D.sardMap p hq ε c ε hp) w w = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => D.sardMap p hq ε c ε hp (t • w))
          (fderiv ℝ (D.sardMap p hq ε c ε hp) w w) 1 := by
        have h2 : HasDerivAt (fun t : ℝ => t • w) w 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
        have h3 : HasFDerivAt (D.sardMap p hq ε c ε hp) (fderiv ℝ (D.sardMap p hq ε c ε hp) w)
            ((1 : ℝ) • w) := by
          rw [one_smul]; exact hS.differentiableAt.hasFDerivAt
        exact h3.comp_hasDerivAt (1 : ℝ) h2
      have h4 : HasDerivAt (fun t : ℝ => D.sardMap p hq ε c ε hp (t • w)) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (D.sardMap p hq ε c ε hp w)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        change ModelField.scaledNegativePart _ ((D.chart p hp).χ.symm (D.landing p hq ε c ε (t • w))) =
          ModelField.scaledNegativePart _ ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))
        rw [D.landing_smul p hq ε c ε ht hw0']
      exact h1.unique h4
    have hRCd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (Sg w) := by rw [hSgw]; exact hRCd y hyA
    have hnhds : ∀ᶠ w' in 𝓝 w, w' ≠ 0 := isOpen_ne.mem_nhds hw0'
    have hRCSg : HasFDerivAt (fun w' => D.rightCoord p hp ε (Sg w'))
        ((ModelField.negPartL (D.chart p hp).hk).comp (fderiv ℝ X w)) w := by
      refine ((ModelField.negPartL _).hasFDerivAt.comp w hXd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with w' hw'
      change negPart (D.chart p hp).hk ((D.chart p hp).χ.symm
        (D.flow (f (Sg w') - (f p + ε)) (Sg w'))) = _
      rw [hSgf w' hw']
      rfl
    have hRCchain : ∀ v', dG _ (D.rightCoord p hp ε) (Wd.ψ y)
        (mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w v') =
        (ModelField.negPartL (D.chart p hp).hk) (fderiv ℝ X w v') := by
      intro v'
      have hA := (hRCd'.hasMFDerivAt.comp w
        ((hSgs w hw0').mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have hB := (hasMFDerivAt_iff_hasFDerivAt.2 hRCSg).mfderiv
      have := congrArg (fun L => L v') (hA.symm.trans hB)
      rw [← hSgw]
      exact this
    have hSu : ∀ j, fderiv ℝ (D.sardMap p hq ε c ε hp) w (u j) =
        ‖posPart (D.chart p hp).hk (X w)‖ •
          dG _ (D.rightCoord p hp ε) (Wd.ψ y) (frameVec E y (SL y j)) := by
      intro j
      have h1 := hRCchain (u j)
      rw [hdu j] at h1
      rw [hS.fderiv, h1]
      rfl
    have hκ : 0 < Real.sqrt (2 * ε) / ‖eqv.symm w‖ :=
      div_pos (Real.sqrt_pos.2 (mul_pos two_pos hε)) (norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw0'))
    rw [hO, Matrix.det_smul, sign_mul, sign_pow, sign_pos hκ, one_pow, one_mul, mul_comm,
      ← sign_mul, ← Matrix.det_mul]
    obtain ⟨SM, hSM⟩ : ∃ M, M = SardData.matrix (D.sardMap p hq ε c ε hp) w := ⟨_, rfl⟩
    rw [← hSM]
    have hProw : ∀ i j : Fin (D.chart q hq).k, (SM * Umat w u) i j =
        if (i : ℕ) = 0 then w ⬝ᵥ (fun k => Umat w u k j) else
          if h : (i : ℕ) - 1 < (D.chart p hp).k then
            fderiv ℝ (D.sardMap p hq ε c ε hp) w (fun k => Umat w u k j) ⟨(i : ℕ) - 1, h⟩ else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi : (i : ℕ) = 0
      · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, dotProduct]
      · by_cases h2 : (i : ℕ) - 1 < (D.chart p hp).k
        · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, h2, ↓reduceDIte]
          exact hlin ((EuclideanSpace.proj (⟨(i : ℕ) - 1, h2⟩ : Fin (D.chart p hp).k)).comp
            (fderiv ℝ (D.sardMap p hq ε c ε hp) w)) _
        · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, h2, ↓reduceDIte,
            zero_mul, Finset.sum_const_zero]
    have hcol0 : ∀ j : Fin (D.chart q hq).k, (j : ℕ) = 0 → (fun k => Umat w u k j) = w := by
      intro j hj
      funext k
      simp only [Umat, Matrix.of_apply, hj, ↓reduceDIte]
    have hcols : ∀ j : Fin (D.chart q hq).k, ∀ b : Fin ℓ, (j : ℕ) = b + 1 →
        (fun k => Umat w u k j) = u b := by
      intro j b hj
      funext k
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp only [Umat, Matrix.of_apply, hj0, ↓reduceDIte]
      have hb : (⟨(j : ℕ) - 1, by omega⟩ : Fin ℓ) = b := Fin.ext (Nat.sub_eq_of_eq_add hj)
      rw [hb]
    let e : Fin (D.chart q hq).k ≃ Fin (ℓ + 1) := finCongr hkq
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hzero_col : ∀ i : Fin ℓ, (SM * Umat w u).submatrix e.symm e.symm i.succ 0 = 0 := by
      intro i
      simp only [Matrix.submatrix_apply]
      rw [hProw]
      have h1 : ((e.symm i.succ : Fin (D.chart q hq).k) : ℕ) = i + 1 := by simp [e]
      have h2 : ((e.symm 0 : Fin (D.chart q hq).k) : ℕ) = 0 := by simp [e]
      have h3 : (i : ℕ) + 1 - 1 < (D.chart p hp).k := by omega
      simp only [h1, Nat.add_one_ne_zero, ↓reduceIte]
      rw [dite_eq_left (by omega), hcol0 _ h2, hSray]
      rfl
    simp only [hzero_col, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h00 : (SM * Umat w u).submatrix e.symm e.symm 0 0 = w ⬝ᵥ w := by
      simp only [Matrix.submatrix_apply]
      rw [hProw]
      have h2 : ((e.symm 0 : Fin (D.chart q hq).k) : ℕ) = 0 := by simp [e]
      simp only [h2, ↓reduceIte]
      rw [hcol0 _ h2]
    have hsub : ((SM * Umat w u).submatrix e.symm e.symm).submatrix (Fin.succAbove 0) Fin.succ =
        ‖posPart (D.chart p hp).hk (X w)‖ • Qm y := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.smul_apply, smul_eq_mul]
      rw [hProw]
      have h1 : ((e.symm a.succ : Fin (D.chart q hq).k) : ℕ) = a + 1 := by simp [e]
      have h2 : ((e.symm b.succ : Fin (D.chart q hq).k) : ℕ) = b + 1 := by simp [e]
      simp only [h1, Nat.add_one_ne_zero, ↓reduceIte]
      rw [dite_eq_left (by omega), hcols _ b h2, hSu b]
      have h4 : (⟨(a : ℕ) + 1 - 1, by omega⟩ : Fin (D.chart p hp).k) = Fin.cast hkp.symm a :=
        Fin.ext (by simp)
      simp only [h4]
      change ‖_‖ * _ = ‖_‖ * (AR y).mulVec (SL y b) (Fin.cast hkp.symm a)
      rw [← hArow]
      rfl
    have hww : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm fun h => hw0' (dotProduct_self_eq_zero.1 h))
    rw [h00, hsub, Matrix.det_smul, Fintype.card_fin, Fin.val_zero, pow_zero, one_mul, sign_mul,
      sign_mul, sign_pow, sign_pos hww, sign_pos (norm_pos_iff.2 hv0), one_pow, one_mul, one_mul]
  have hSRi : ∀ y ∈ KA, LinearIndependent ℝ (SR y) := fun y hy => by
    have h := (hindR y hy).comp Fin.succ (Fin.succ_injective _)
    simpa using h
  have hkerSR : ∀ y ∈ KA, ∀ c' : Fin (n - 1) → ℝ, (AR y).mulVec c' = 0 →
      c' ∈ Submodule.span ℝ (Set.range (SR y)) := by
    intro y hy c' hc'
    have hle : Submodule.span ℝ (Set.range (SR y)) ≤ LinearMap.ker (Matrix.mulVecLin (AR y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hSRA y hy i
    have hker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (AR y))) = n - 1 - ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (AR y))
      have htop : LinearMap.range (Matrix.mulVecLin (AR y)) = ⊤ :=
        LinearMap.range_eq_top.2 (hARs y hy)
      rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card (hSRi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hc'
  let Nmat : (Fin 2 → ℝ) → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun y =>
    Matrix.of fun a k => if h : (a : ℕ) < ℓ then AR y (Fin.cast hkp.symm ⟨a, h⟩) k else
      SR y ⟨(a : ℕ) - ℓ, by omega⟩ k
  have hNdet : ∀ y ∈ KA, (Nmat y).det ≠ 0 := by
    have hℓ_le : ℓ ≤ n - 1 := by omega
    intro y hy h0
    obtain ⟨c', hc0, hc'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc0
    have hA : (AR y).mulVec c' = 0 := by
      funext a
      have ha : (a : ℕ) < ℓ := by simpa only [hkp] using a.isLt
      have := congrFun hc' ⟨a, ha.trans_le hℓ_le⟩
      simp only [Matrix.mulVec, Nmat, dotProduct, Matrix.of_apply, ha, ↓reduceDIte, Fin.cast_mk,
        Fin.eta, Pi.zero_apply] at this
      exact this
    have hB : ∀ b, SR y b ⬝ᵥ c' = 0 := by
      intro b
      have hbound : ℓ + (b : ℕ) < n - 1 := calc
        ℓ + (b : ℕ) < ℓ + (n - 1 - ℓ) := Nat.add_lt_add_left b.isLt ℓ
        _ = n - 1 := Nat.add_sub_of_le hℓ_le
      have := congrFun hc' ⟨ℓ + b, hbound⟩
      have hb : ¬ (ℓ + (b : ℕ) < ℓ) := not_lt_of_ge (Nat.le_add_right ℓ (b : ℕ))
      simp only [Matrix.mulVec, Nmat, dotProduct, Matrix.of_apply, hb, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta, Pi.zero_apply] at this
      exact this
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hkerSR y hy c' hA)
    have hcc : c' ⬝ᵥ c' = 0 := by
      conv_lhs => arg 1; rw [← hβ]
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun b _ => by rw [smul_dotProduct, hB b, smul_zero]
    exact dotProduct_self_eq_zero.1 hcc
  have hNc : ContinuousOn (fun y => (Nmat y).det) KA := by
    refine (continuous_id.matrix_det).comp_continuousOn ?_
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun k => ?_
    by_cases ha : (a : ℕ) < ℓ
    · simp only [Matrix.of_apply, ha, ↓reduceDIte]
      exact continuousOn_pi.1 (continuousOn_pi.1 hARc _) k
    · simp only [Matrix.of_apply, ha, ↓reduceDIte]
      exact continuousOn_pi.1 (continuousOn_pi.1 hSRc _) k
  have hy₁KA : (![-1, 0] : Fin 2 → ℝ) ∈ KA := by
    change (![-1, 0] : Fin 2 → ℝ) ∈ whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hy₂KA : (![1, 0] : Fin 2 → ℝ) ∈ KA := by
    change (![1, 0] : Fin 2 → ℝ) ∈ whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hNsgn : SignType.sign (Nmat ![-1, 0]).det = SignType.sign (Nmat ![1, 0]).det := by
    have hmaps : ∀ t ∈ Icc (0 : ℝ) Real.pi, ζ (fun _ => t) ∈ KA :=
      fun t ht => @hζKA (fun _ => t) ((hKΘmem (fun _ => t)).2 ht)
    have hct : Continuous (fun t : ℝ => ζ (fun _ => t)) :=
      hζc.comp (continuous_pi fun _ => continuous_id)
    have h := sign_eq_of_continuousOn_nonzero (fun t => (Nmat (ζ (fun _ => t))).det) 0 Real.pi Real.pi_pos.le
      (hNc.comp hct.continuousOn hmaps) fun t ht => hNdet _ (hmaps t ht)
    have hz0 : ζ (fun _ => 0) = ![1, 0] := by
      rw [hζdef]; simp only [Real.cos_zero, Real.sin_zero]
    have hzπ : ζ (fun _ => Real.pi) = ![-1, 0] := by
      rw [hζdef]; simp only [Real.cos_pi, Real.sin_pi]
    rw [hz0, hzπ] at h
    exact h.symm
  have hC1 : ∀ y ∈ KD, y ∈ KA → SignType.sign (blockMat (SL y) (SR y)).det *
      SignType.sign (Nmat y).det = SignType.sign (Qm y).det := by
    intro y _ hyA
    exact sign_blockMat_mul_kernel_complement (by omega) hkp (AR y) (SL y) (SR y)
      (hSRi y hyA) (hSRA y hyA)
  have hcs₁ := hcorner ![-1, 0] w₁ hy₁KD hy₁KA hw₁ Wd.corner₁.symm
  have hcs₂ := hcorner ![1, 0] w₂ hy₂KD hy₂KA hw₂ Wd.corner₂.symm
  have hC₁ := hC1 ![-1, 0] hy₁KD hy₁KA
  have hC₂ := hC1 ![1, 0] hy₂KD hy₂KA
  have hs₁' : SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₁).det = 1 := by
    have h := hs₁
    unfold sardSign SardData.sign at h
    generalize SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₁).det = σ at h ⊢
    revert h
    cases σ <;> decide
  have hs₂' : SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₂).det = -1 := by
    have h := hs₂
    unfold sardSign SardData.sign at h
    generalize SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₂).det = σ at h ⊢
    revert h
    cases σ <;> decide
  have hOne : SignType.sign (Omat ![-1, 0]).det ≠ 0 := by
    rw [Ne, sign_eq_zero_iff]; exact hOdet _ hy₁KD
  have hNne : SignType.sign (Nmat ![-1, 0]).det ≠ 0 := by
    rw [Ne, sign_eq_zero_iff]; exact hNdet _ hy₁KA
  have key : ∀ x₁ x₂ o nn : SignType, x₁ * nn = o * 1 → x₂ * nn = o * (-1) → o ≠ 0 → nn ≠ 0 →
      x₁ = -x₂ ∧ x₁ ≠ 0 := by decide
  rw [hs₁'] at hcs₁
  rw [hs₂', ← hOsgn] at hcs₂
  rw [← hNsgn] at hC₂
  obtain ⟨hsign, hne⟩ := key _ _ _ _ (hC₁.trans hcs₁.symm) (hC₂.trans hcs₂.symm) hOne hNne
  have hdetne : (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hne
    exact hne rfl
  refine ⟨T, SL, SR, ⟨hTc, hTi, hSLc, hSRc, fun y hy h1 => hindL y ⟨hy, h1⟩, fun y hy h1 => ?_,
    fun y hy h1 => hindR y ⟨hy, h1⟩, fun y hy h1 => ?_, hsign, hdetne⟩,
    hTv, fun y hy h1 i => (hkerA _ _ y _).2 (hSLA y ⟨hy, h1⟩ i),
    fun y hy h1 i => (hkerA _ _ y _).2 (hSRA y ⟨hy, h1⟩ i)⟩
  · simp only [hSLdef, ↓reduceDIte]
  · simp only [hSRdef, ↓reduceDIte]
    rfl


end GradientLikeStrip

end DifferentialGeometry.Topology
end
