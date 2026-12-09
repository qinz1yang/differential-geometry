module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Normed.LinearMap
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
public import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem isLocalDiffeomorphOn_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F}
    {S : Set E} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hd : ∀ x ∈ S, Injective (fderiv ℝ f x)) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f S := by
  apply hf.contMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv hS (by simp)
  intro x hx
  rw [mfderiv_eq_fderiv]
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f x : E →ₗ[ℝ] F)
    ⟨hd x hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF
      (f := (fderiv ℝ f x : E →ₗ[ℝ] F))).mp (hd x hx)⟩).toContinuousLinearEquiv,
    by ext x; rfl⟩

namespace Diffeomorph

theorem symm_eq_id_of_germ_id (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hg : (D : ℝ → ℝ) =ᶠ[𝓝 0] id) :
    (D.symm : ℝ → ℝ) =ᶠ[𝓝 0] id := by
  have h0 : D 0 = 0 := hg.self_of_nhds
  have hi0 : D.symm 0 = 0 := by
    apply D.injective
    change D (D.symm 0) = D 0
    rw [D.apply_symm_apply, h0]
  have ht : Tendsto D.symm (𝓝 0) (𝓝 0) := by
    simpa only [hi0] using D.symm.continuous.tendsto 0
  filter_upwards [hg.comp_tendsto ht] with y hy
  change D (D.symm y) = D.symm y at hy
  simpa only [D.apply_symm_apply, id_eq] using hy.symm

end Diffeomorph

theorem isLocalDiffeomorphAt_prodMap_of_pos_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, 0 < deriv f x) (p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.map (fun r : ℝ => f (8 * (r - 1))) id) p := by
  have hF : ContDiff ℝ ∞ (fun r : ℝ => f (8 * (r - 1))) :=
    hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc : ContDiff ℝ ∞ (Prod.map (fun r : ℝ => f (8 * (r - 1))) (id : ℝ → ℝ)) :=
    hF.prodMap contDiff_id
  apply _root_.isLocalDiffeomorphAt_of_contDiffOn_of_bijective isOpen_univ (mem_univ p)
    hc.contDiffOn
  have hd1 : HasDerivAt (fun r : ℝ => f (8 * (r - 1))) (deriv f (8 * (p.1 - 1)) * 8) p.1 := by
    have hd : HasDerivAt f (deriv f (8 * (p.1 - 1))) (8 * (p.1 - 1)) :=
      ((hf.differentiable (by simp)) _).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ => 8 * (r - 1)) 8 p.1 := by
      simpa using ((hasDerivAt_id p.1).sub_const 1).const_mul 8
    exact hd.comp p.1 hlin
  have hD := hd1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
  rw [hD.fderiv]
  have hne : deriv f (8 * (p.1 - 1)) * 8 ≠ 0 := by
    have := hfd (8 * (p.1 - 1))
    positivity
  refine (Prod.map_bijective (f := ⇑((1 : ℝ →L[ℝ] ℝ).smulRight (deriv f (8 * (p.1 - 1)) * 8)))
    (g := ⇑(ContinuousLinearMap.id ℝ ℝ))).mpr ⟨⟨fun v w hvw => ?_, fun w => ?_⟩,
      Function.bijective_id⟩
  · have h1 : v * (deriv f (8 * (p.1 - 1)) * 8) = w * (deriv f (8 * (p.1 - 1)) * 8) := by
      simpa using hvw
    exact mul_right_cancel₀ hne h1
  · refine ⟨w / (deriv f (8 * (p.1 - 1)) * 8), ?_⟩
    have h2 : w / (deriv f (8 * (p.1 - 1)) * 8) * (deriv f (8 * (p.1 - 1)) * 8) = w :=
      div_mul_cancel₀ w hne
    simpa using h2

theorem isLocalDiffeomorphAt_prodMap_snd_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ y, 0 < deriv g y) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (Prod.map (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun τ : ℝ => g (8 * τ))) q := by
  have hF : ContDiff ℝ ∞ (fun τ : ℝ => g (8 * τ)) := hg.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ ∞ (Prod.map (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun τ : ℝ => g (8 * τ))) := contDiff_id.prodMap hF
  apply _root_.isLocalDiffeomorphAt_of_contDiffOn_of_bijective isOpen_univ (mem_univ q)
    hc.contDiffOn
  have hd1 : HasDerivAt (fun τ : ℝ => g (8 * τ)) (deriv g (8 * q.2) * 8) q.2 := by
    have hd : HasDerivAt g (deriv g (8 * q.2)) (8 * q.2) :=
      ((hg.differentiable (by simp)) _).hasDerivAt
    have hlin : HasDerivAt (fun τ : ℝ => 8 * τ) 8 q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul 8
    exact hd.comp q.2 hlin
  have hD := (hasFDerivAt_id q.1).prodMap q hd1.hasFDerivAt
  rw [hD.fderiv]
  have hne : deriv g (8 * q.2) * 8 ≠ 0 := by
    have := hgd (8 * q.2)
    positivity
  exact (Prod.map_bijective).mpr ⟨Function.bijective_id,
    ContinuousLinearMap.bijective_smulRight_one hne⟩

theorem isOpen_setOf_bijective_fderiv_inner_pos
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) :
    IsOpen {q | q ∈ D ∧ fderiv ℝ G q ∈ range ((↑) : ((EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
        0 < inner ℝ (G q) (fderiv ℝ G q (0, 1))} := by
  have hF : ContinuousOn (fun q => (G q, fderiv ℝ G q)) D :=
    hG.continuousOn.prodMk (hG.continuousOn_fderiv_of_isOpen hD (by simp))
  have hT1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) × ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) | x.2 ∈ range ((↑) : ((EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ]
        EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))} :=
    ContinuousLinearEquiv.isOpen.preimage continuous_snd
  have hT2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) × ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) | 0 < inner ℝ x.1 (x.2 (0, 1))} :=
    isOpen_lt continuous_const
      (continuous_fst.inner (continuous_snd.clm_apply continuous_const))
  exact hF.isOpen_inter_preimage hD (hT1.inter hT2)

end DifferentialGeometry.Analysis
