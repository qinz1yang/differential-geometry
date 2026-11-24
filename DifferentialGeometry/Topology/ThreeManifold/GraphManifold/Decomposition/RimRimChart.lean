module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Standard
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeCircleTube
public import DifferentialGeometry.Topology.Connected.Clopen
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem CircleBundle.isConnected_fibre (R : CircleBundle W) (c : R.Base) :
    IsConnected (R.fibre c) := by
  have hK : ({c} : Set R.Base) ⊆ R.neighborhood c :=
    singleton_subset_iff.mpr (R.mem_neighborhood c)
  have h := R.tube_eq_image c hK
  change R.tube {c} = _ at h
  have hfib : R.fibre c = R.tube {c} := rfl
  rw [hfib, h]
  have hpt : (Subtype.val ⁻¹' ({c} : Set R.Base) : Set (R.neighborhood c)) =
      {⟨c, R.mem_neighborhood c⟩} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      exact Subtype.ext hx
    · intro hx
      rw [hx]
  rw [hpt]
  exact (isConnected_singleton.prod isConnected_univ).image _
    (continuous_subtype_val.comp
      (continuous_subtype_val.comp (R.trivialization c).symm.continuous)).continuousOn

theorem CircleBundle.range_eq_fibre (R : CircleBundle W) {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [Nonempty S] (f : S → W.Carrier) (hf : Continuous f) {c : R.Base}
    (hfib : range f ⊆ R.fibre c) {T : Set W.Carrier} (hT : IsOpen T) (hfT : range f ⊆ T)
    (hTf : R.fibre c ∩ T ⊆ range f) : range f = R.fibre c := by
  obtain ⟨s⟩ := ‹Nonempty S›
  exact eq_of_isCompact_of_isOpen_inter (R.isConnected_fibre c) (isCompact_range hf)
    ⟨f s, ⟨s, rfl⟩⟩ hfib hT hfT hTf

def rimReparam (lam : ℝ) (τ : ℝ → ℝ) (b : Bool) (p : Circle × (ℝ × ℝ)) :
    Circle × (ℝ × ℝ) :=
  (p.1, (lam * p.2.1, endCoord b (τ p.2.2)))

theorem contDiff_endCoord_comp {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (b : Bool) :
    ContDiff ℝ ∞ (fun y => endCoord b (τ y)) := by
  cases b
  · exact hτ
  · exact contDiff_const.sub hτ

theorem hasDerivAt_endCoord_comp {τ : ℝ → ℝ} {τ' y : ℝ} (hτ : HasDerivAt τ τ' y) (b : Bool) :
    HasDerivAt (fun y => endCoord b (τ y)) (if b then -τ' else τ') y := by
  cases b
  · exact hτ
  · have h := (hasDerivAt_const y (1 : ℝ)).sub hτ
    rw [zero_sub] at h
    exact h

theorem contMDiff_rimReparam (lam : ℝ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (b : Bool) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞ (rimReparam lam τ b) := by
  have hA : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (lam * v.1, endCoord b (τ v.2))) :=
    (contDiff_const.mul contDiff_fst).prodMk ((contDiff_endCoord_comp hτ b).comp contDiff_snd)
  exact contMDiff_fst.prodMk (hA.contMDiff.comp contMDiff_snd)

theorem rimReparam_injOn {lam : ℝ} (hlam : lam ≠ 0) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a : ℝ} (hτd : ∀ y ∈ Icc (-a) a, 0 < deriv τ y) (b : Bool) :
    InjOn (rimReparam lam τ b) {p | p.2 ∈ rimBox a} := by
  have hmono : StrictMonoOn τ (Icc (-a) a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-a) a) hτ.continuous.continuousOn
      fun y hy => ?_
    rw [interior_Icc] at hy
    exact hτd y ⟨hy.1.le, hy.2.le⟩
  rintro p hp p' hp' h
  simp only [rimReparam, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx : p.2.1 = p'.2.1 := mul_left_cancel₀ hlam h2
  have hτy : τ p.2.2 = τ p'.2.2 := by
    cases b
    · exact h3
    · simp only [endCoord, ite_true] at h3
      linarith
  have hy : p.2.2 = p'.2.2 :=
    hmono.injOn ⟨by linarith [(abs_lt.mp hp.2).1], (abs_lt.mp hp.2).2.le⟩
      ⟨by linarith [(abs_lt.mp hp'.2).1], (abs_lt.mp hp'.2).2.le⟩ hτy
  exact Prod.ext h1 (Prod.ext hx hy)

theorem rimReparam_mfderiv_injective {lam : ℝ} (hlam : lam ≠ 0) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (b : Bool) (p : Circle × (ℝ × ℝ)) (hτp : deriv τ p.2.2 ≠ 0) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ))
      (rimReparam lam τ b) p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set A : ℝ × ℝ → ℝ × ℝ := fun v => (lam * v.1, endCoord b (τ v.2)) with hAdef
  have hAc : ContDiff ℝ ∞ A :=
    (contDiff_const.mul contDiff_fst).prodMk ((contDiff_endCoord_comp hτ b).comp contDiff_snd)
  have hprod : rimReparam lam τ b = Prod.map id A := rfl
  have hidd : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) p.1 := mdifferentiableAt_id
  have hAd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A p.2 :=
    (hAc.contMDiff p.2).mdifferentiableAt hn
  rw [hprod, mfderiv_prodMap hidd hAd, mfderiv_id]
  set d : ℝ := if b then -deriv τ p.2.2 else deriv τ p.2.2 with hd
  have hd0 : d ≠ 0 := by
    rw [hd]
    split_ifs
    · exact neg_ne_zero.mpr hτp
    · exact hτp
  have hτD : HasDerivAt τ (deriv τ p.2.2) p.2.2 :=
    ((hτ.differentiable (by simp)) p.2.2).hasDerivAt
  have hE := hasDerivAt_endCoord_comp hτD b
  have hAF : HasFDerivAt A ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p.2 := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact (hasFDerivAt_fst.const_mul lam)
    · exact hE.comp_hasFDerivAt p.2 hasFDerivAt_snd
  have hAm : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A p.2 = (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderiv_eq_fderiv, hAF.fderiv]
    rfl
  rw [hAm]
  intro w w' h
  have h' : ((w.1, (lam * w.2.1, d * w.2.2)) : EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)) =
      (w'.1, (lam * w'.2.1, d * w'.2.2)) := h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  exact Prod.ext h1 (Prod.ext (mul_left_cancel₀ hlam h2) (mul_left_cancel₀ hd0 h3))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
