module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.Morse.Attachment.ModelCell
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Defs
public import DifferentialGeometry.Topology.Homotopy.SphereFilling

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_sphere_arc {N : ℕ} (hN : 3 ≤ N) (S : Finset (EuclideanSpace ℝ (Fin N)))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (hne : z₁ ≠ z₂)
    (h₁S : z₁ ∉ S) (h₂S : z₂ ∉ S) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ (-1) = z₁ ∧
      γ 1 = z₂ ∧ InjOn γ (Icc (-2) 2) ∧ (∀ t, deriv γ t ≠ 0) ∧ ∀ t ∈ Icc (-2 : ℝ) 2, γ t ∉ S := by
  classical
  have hperp : ∀ x y : EuclideanSpace ℝ (Fin N), ∃ u : EuclideanSpace ℝ (Fin N), u ≠ 0 ∧
      inner ℝ x u = 0 ∧ inner ℝ y u = 0 := by
    intro x y
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ {x, y}
    have hK1 : Module.finrank ℝ K ≤ 2 := by
      have h := finrank_span_le_card (R := ℝ) ({x, y} : Set (EuclideanSpace ℝ (Fin N)))
      refine h.trans ?_
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    have hK2 := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hK2
    have hK3 : Kᗮ ≠ ⊥ := by
      intro h
      rw [← Submodule.finrank_eq_zero] at h
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK3
    rw [Submodule.mem_orthogonal] at hu
    exact ⟨u, hu0, hu x (Submodule.subset_span (by simp)),
      hu y (Submodule.subset_span (by simp))⟩
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin N), d = (1 / 2 : ℝ) • (z₂ - z₁) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin N), m = (1 / 2 : ℝ) • (z₁ + z₂) := ⟨_, rfl⟩
  have hdm : inner ℝ d m = 0 := by
    rw [hd, hm, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h₁, h₂,
      real_inner_comm z₁ z₂]
    ring
  have hd0 : d ≠ 0 := by
    rw [hd]
    intro h
    rw [smul_eq_zero] at h
    rcases h with h | h
    · norm_num at h
    · exact hne (sub_eq_zero.mp h).symm
  obtain ⟨u, hu0, hdu, hmu⟩ := hperp d m
  obtain ⟨w, ρ, hw0, hρ, hmρ, hdw, hwu⟩ : ∃ w : EuclideanSpace ℝ (Fin N), ∃ ρ : ℝ, w ≠ 0 ∧
      0 ≤ ρ ∧ m = ρ • w ∧ inner ℝ d w = 0 ∧ inner ℝ w u = 0 := by
    by_cases hm0 : m = 0
    · obtain ⟨v, hv0, hdv, huv⟩ := hperp d u
      exact ⟨v, 0, hv0, le_rfl, by simp [hm0], hdv, by rw [real_inner_comm]; exact huv⟩
    · exact ⟨m, 1, hm0, zero_le_one, by simp, hdm, hmu⟩
  have hwd : inner ℝ w d = 0 := by rw [real_inner_comm]; exact hdw
  have hud : inner ℝ u d = 0 := by rw [real_inner_comm]; exact hdu
  have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hwu
  have hD : 0 < ‖d‖ ^ 2 := by positivity
  have hW : 0 < ‖w‖ ^ 2 := by positivity
  have hU : 0 < ‖u‖ ^ 2 := by positivity
  let a : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun θ t =>
    t • d + (ρ + 1 - t ^ 2) • w + ((1 - t ^ 2) * θ) • u
  have hid : ∀ θ t, inner ℝ (a θ t) d = t * ‖d‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwd, hud]
    ring
  have hiw : ∀ θ t, inner ℝ (a θ t) w = (ρ + 1 - t ^ 2) * ‖w‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hdw, huw]
    ring
  have hiu : ∀ θ t, inner ℝ (a θ t) u = ((1 - t ^ 2) * θ) * ‖u‖ ^ 2 := by
    intro θ t
    simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hdu, hwu]
    ring
  have ha0 : ∀ θ t, a θ t ≠ 0 := by
    intro θ t h
    have e1 := hid θ t
    have e2 := hiw θ t
    rw [h, inner_zero_left] at e1 e2
    have ht : t = 0 := by
      rcases mul_eq_zero.mp e1.symm with h' | h'
      · exact h'
      · exact absurd h' hD.ne'
    subst ht
    nlinarith
  have hkey : ∀ θ θ' t t' μ : ℝ, 0 < μ → a θ t = μ • a θ' t' →
      μ = 1 ∧ t = t' ∧ (1 - t ^ 2) * θ = (1 - t ^ 2) * θ' := by
    intro θ θ' t t' μ hμ h
    have e1 := congrArg (fun x => inner ℝ x d) h
    have e2 := congrArg (fun x => inner ℝ x w) h
    have e3 := congrArg (fun x => inner ℝ x u) h
    simp only [real_inner_smul_left, hid, hiw, hiu] at e1 e2 e3
    have f1 : t = μ * t' := by
      have : (t - μ * t') * ‖d‖ ^ 2 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hD.ne'
    have f2 : ρ + 1 - t ^ 2 = μ * (ρ + 1 - t' ^ 2) := by
      have : (ρ + 1 - t ^ 2 - μ * (ρ + 1 - t' ^ 2)) * ‖w‖ ^ 2 = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hW.ne'
    have f3 : (1 - μ) * (ρ + 1 + μ * t' ^ 2) = 0 := by
      rw [f1] at f2
      linear_combination f2
    have hμ1 : μ = 1 := by
      rcases mul_eq_zero.mp f3 with h' | h'
      · linarith
      · nlinarith [sq_nonneg t']
    subst hμ1
    have htt : t = t' := by linarith
    subst htt
    refine ⟨rfl, rfl, ?_⟩
    have : ((1 - t ^ 2) * θ - (1 - t ^ 2) * θ') * ‖u‖ ^ 2 = 0 := by linear_combination e3
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hU.ne'
  have haend : ∀ θ, a θ (-1) = z₁ ∧ a θ 1 = z₂ := by
    intro θ
    have e1 : ρ + 1 - (-1 : ℝ) ^ 2 = ρ := by ring
    have e2 : (1 - (-1 : ℝ) ^ 2) * θ = 0 := by ring
    have e3 : ρ + 1 - (1 : ℝ) ^ 2 = ρ := by ring
    have e4 : (1 - (1 : ℝ) ^ 2) * θ = 0 := by ring
    simp only [a, e1, e2, e3, e4, zero_smul, add_zero, ← hmρ]
    rw [hd, hm]
    constructor <;> module
  have hacd : ∀ θ, ContDiff ℝ ∞ (a θ) := by
    intro θ
    simp only [a]
    fun_prop
  let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun θ t => ‖a θ t‖⁻¹ • a θ t
  have hnorm0 : ∀ θ t, ‖a θ t‖ ≠ 0 := fun θ t => norm_ne_zero_iff.mpr (ha0 θ t)
  have hγcd : ∀ θ, ContDiff ℝ ∞ (γ θ) := by
    intro θ
    exact ((ContDiff.norm ℝ (hacd θ) (ha0 θ)).inv (hnorm0 θ)).smul (hacd θ)
  have hγn : ∀ θ t, ‖γ θ t‖ = 1 := by
    intro θ t
    simp only [γ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hnorm0 θ t)
  have hγend : ∀ θ, γ θ (-1) = z₁ ∧ γ θ 1 = z₂ := by
    intro θ
    refine ⟨?_, ?_⟩
    · simp only [γ, (haend θ).1, h₁, inv_one, one_smul]
    · simp only [γ, (haend θ).2, h₂, inv_one, one_smul]
  have hγeq : ∀ θ θ' t t', γ θ t = γ θ' t' →
      a θ t = (‖a θ t‖ * ‖a θ' t'‖⁻¹) • a θ' t' := by
    intro θ θ' t t' h
    have h' : ‖a θ t‖⁻¹ • a θ t = ‖a θ' t'‖⁻¹ • a θ' t' := h
    rw [mul_smul, ← h', smul_smul, mul_inv_cancel₀ (hnorm0 θ t), one_smul]
  have hμpos : ∀ θ θ' t t', 0 < ‖a θ t‖ * ‖a θ' t'‖⁻¹ := by
    intro θ θ' t t'
    have := norm_pos_iff.mpr (ha0 θ t)
    have := norm_pos_iff.mpr (ha0 θ' t')
    positivity
  have hsub : ∀ s ∈ (S : Set (EuclideanSpace ℝ (Fin N))),
      {θ : ℝ | ∃ t, γ θ t = s}.Subsingleton := by
    intro s hs θ₁ hθ₁ θ₂ hθ₂
    obtain ⟨t₁, ht₁⟩ := hθ₁
    obtain ⟨t₂, ht₂⟩ := hθ₂
    obtain ⟨-, -, hθθ⟩ := hkey θ₁ θ₂ t₁ t₂ _ (hμpos θ₁ θ₂ t₁ t₂)
      (hγeq θ₁ θ₂ t₁ t₂ (ht₁.trans ht₂.symm))
    by_cases h1 : 1 - t₁ ^ 2 = 0
    · exfalso
      have hs' : s ∈ S := Finset.mem_coe.mp hs
      have : t₁ = -1 ∨ t₁ = 1 := by
        have : (t₁ + 1) * (t₁ - 1) = 0 := by linear_combination -h1
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases this with h | h
      · rw [h, (hγend θ₁).1] at ht₁
        exact h₁S (ht₁ ▸ hs')
      · rw [h, (hγend θ₁).2] at ht₁
        exact h₂S (ht₁ ▸ hs')
    · exact mul_left_cancel₀ h1 hθθ
  have hfin : (⋃ s ∈ (S : Set (EuclideanSpace ℝ (Fin N))), {θ : ℝ | ∃ t, γ θ t = s}).Finite :=
    S.finite_toSet.biUnion fun s hs => (hsub s hs).finite
  obtain ⟨θ, hθ⟩ := hfin.exists_notMem
  refine ⟨γ θ, hγcd θ, hγn θ, (hγend θ).1, (hγend θ).2, ?_, ?_, ?_⟩
  · intro s _ t _ h
    exact (hkey θ θ s t _ (hμpos θ θ s t) (hγeq θ θ s t h)).2.1
  · intro t h0
    have hA : HasDerivAt (a θ) ((1 : ℝ) • d + (-(2 * t)) • w + (-(2 * t) * θ) • u) t := by
      have h1 := (hasDerivAt_id t).smul_const d
      have h2 := ((hasDerivAt_pow 2 t).const_sub (ρ + 1)).smul_const w
      have h3 := (((hasDerivAt_pow 2 t).const_sub 1).mul_const θ).smul_const u
      convert (h1.add h2).add h3 using 1
      · funext y
        simp only [a, Pi.add_apply, id]
      · norm_num
    have hr : DifferentiableAt ℝ (fun t => ‖a θ t‖) t :=
      ((ContDiff.norm ℝ (hacd θ) (ha0 θ)).differentiable (by simp)) t
    have hg : DifferentiableAt ℝ (γ θ) t := ((hγcd θ).differentiable (by simp)) t
    have hB := hr.hasDerivAt.smul hg.hasDerivAt
    have hfun : (fun t => ‖a θ t‖) • γ θ = a θ := by
      funext x
      simp only [Pi.smul_apply', γ, smul_smul, mul_inv_cancel₀ (hnorm0 θ x), one_smul]
    rw [hfun, h0, smul_zero, zero_add] at hB
    have hAB := hA.unique hB
    have hAk : (1 : ℝ) • d + (-(2 * t)) • w + (-(2 * t) * θ) • u =
        (deriv (fun t => ‖a θ t‖) t * ‖a θ t‖⁻¹) • a θ t := by
      rw [hAB, mul_smul]
    have e1 := congrArg (fun x => inner ℝ x d) hAk
    have e2 := congrArg (fun x => inner ℝ x w) hAk
    simp only [real_inner_smul_left, hid, hiw, inner_add_left, real_inner_self_eq_norm_sq, hwd,
      hud, huw, hdw] at e1 e2
    set k := deriv (fun t => ‖a θ t‖) t * ‖a θ t‖⁻¹
    have f1 : 1 = k * t := by
      have : (1 - k * t) * ‖d‖ ^ 2 = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hD.ne'
    have f2 : -(2 * t) = k * (ρ + 1 - t ^ 2) := by
      have : (-(2 * t) - k * (ρ + 1 - t ^ 2)) * ‖w‖ ^ 2 = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' hW.ne'
    have : ρ + 1 + t ^ 2 = 0 := by linear_combination (ρ + 1 - t ^ 2) * f1 - t * f2
    nlinarith [sq_nonneg t]
  · intro t _ ht
    apply hθ
    simp only [mem_iUnion]
    exact ⟨γ θ t, ht, t, rfl⟩

theorem exists_disc_of_simplyConnected {Y : Set M} (hY : SimplyConnectedSpace ↥Y) (γ : ℝ → M)
    (hγ : Continuous γ) (hγY : ∀ θ, γ θ ∈ Y) (hper : ∀ θ, γ (θ + 1) = γ θ) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → M, ContinuousOn F (Metric.closedBall 0 1) ∧
      MapsTo F (Metric.closedBall 0 1) Y ∧
      ∀ θ : ℝ, F (WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]) = γ θ := by
  classical
  have hγbar_wd : ∀ a b : ℝ,
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b →
      (fun t : ℝ => (⟨γ t, hγY t⟩ : Y)) a = (fun t : ℝ => (⟨γ t, hγY t⟩ : Y)) b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    apply Subtype.ext
    have hb : b = a + (n : ℝ) := by
      have hn' : (n : ℝ) = -a + b := by simpa using hn
      linarith
    rw [hb]
    simpa using ((show Function.Periodic γ (1 : ℝ) from hper).int_mul n a).symm
  let γbar : C(AddCircle (1 : ℝ), Y) :=
    ⟨Quotient.lift (fun t : ℝ => (⟨γ t, hγY t⟩ : Y)) hγbar_wd,
      (hγ.subtype_mk hγY).quotient_lift hγbar_wd⟩
  let eCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let f : C(Circle, Y) := γbar.comp ⟨eCircle.symm, eCircle.symm.continuous⟩
  let y0 : Y := ⟨γ 0, hγY 0⟩
  let L : Path y0 y0 :=
    { toFun := fun t => ⟨γ t, hγY t⟩
      continuous_toFun := (hγ.comp continuous_subtype_val).subtype_mk _
      source' := by ext; simp [y0]
      target' := by ext; simp [y0, (hper 0).symm] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L (Path.refl y0)
  let J : Type := Set.Icc (0 : ℝ) (0 + 1)
  let Hc : C(unitInterval × J, Y) :=
    ⟨fun p => H (p.1, (⟨p.2.1, ⟨p.2.2.1, by linarith [p.2.2.2]⟩⟩ : unitInterval)),
      H.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩
  let Q : J → Quot (AddCircle.EndpointIdent (1 : ℝ) 0) :=
    Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
  have hQ : Topology.IsQuotientMap Q := isQuotientMap_quot_mk
  let g : unitInterval × Quot (AddCircle.EndpointIdent (1 : ℝ) 0) → Y := fun p =>
    Quot.lift (fun t : J => Hc (p.1, t)) (by
      intro a b h
      cases h
      have hsrc : Hc (p.1, (⟨0, by simp⟩ : J)) = y0 := by
        change H (p.1, (⟨0, by simp⟩ : unitInterval)) = y0
        convert H.source p.1 using 2
      have htgt : Hc (p.1, (⟨0 + 1, by simp⟩ : J)) = y0 := by
        change H (p.1, (⟨0 + 1, by simp⟩ : unitInterval)) = y0
        convert H.target p.1 using 2
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          norm_num
      rw [hsrc, htgt]) p.2
  have hg : Continuous g := by
    apply hQ.continuous_lift_prod_right
    simpa [g, Q] using Hc.continuous
  let eQ : AddCircle (1 : ℝ) ≃ₜ Quot (AddCircle.EndpointIdent (1 : ℝ) 0) :=
    AddCircle.homeoIccQuot (1 : ℝ) 0
  let K : C(unitInterval × Circle, Y) :=
    ⟨fun p => g (p.1, eQ (eCircle.symm p.2)),
      hg.comp (continuous_fst.prodMk
        ((eQ.continuous.comp eCircle.symm.continuous).comp continuous_snd))⟩
  have heQ_coe (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      eQ (t : AddCircle (1 : ℝ)) =
        Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
          (Set.inclusion Set.Ico_subset_Icc_self
            (⟨t, ⟨ht.1, by linarith [ht.2]⟩⟩ : Set.Ico (0 : ℝ) (0 + 1))) := by
    change Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
      (Set.inclusion Set.Ico_subset_Icc_self
        (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)))) = _
    rw [AddCircle.equivIco_coe_eq (show t ∈ Set.Ico (0 : ℝ) (0 + 1) from
      ⟨ht.1, by linarith [ht.2]⟩)]
  have hK0 : ∀ z : Circle, K (0, z) = f z := by
    intro z
    obtain ⟨t, ht, htz⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (eCircle.symm z)
    have hz : z = eCircle (t : AddCircle (1 : ℝ)) := by
      simpa using (congrArg eCircle htz).symm
    rw [hz]
    dsimp only [K, f]
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [eCircle.symm_apply_apply, heQ_coe t ht]
    change Hc (0, Set.inclusion Set.Ico_subset_Icc_self
      (⟨t, ⟨ht.1, by linarith [ht.2]⟩⟩ : Set.Ico (0 : ℝ) (0 + 1))) =
      γbar (t : AddCircle (1 : ℝ))
    change H (0, (⟨t, ⟨ht.1, ht.2.le⟩⟩ : unitInterval)) =
      γbar (t : AddCircle (1 : ℝ))
    rw [H.apply_zero]
    rfl
  have hK1 : ∀ z : Circle, K (1, z) = y0 := by
    intro z
    obtain ⟨t, ht, htz⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (eCircle.symm z)
    have hz : z = eCircle (t : AddCircle (1 : ℝ)) := by
      simpa using (congrArg eCircle htz).symm
    rw [hz]
    dsimp only [K, f]
    simp only [ContinuousMap.coe_mk]
    rw [eCircle.symm_apply_apply, heQ_coe t ht]
    change Hc (1, Set.inclusion Set.Ico_subset_Icc_self
      (⟨t, ⟨ht.1, by linarith [ht.2]⟩⟩ : Set.Ico (0 : ℝ) (0 + 1))) = y0
    change H (1, (⟨t, ⟨ht.1, ht.2.le⟩⟩ : unitInterval)) = y0
    rw [H.apply_one]
    rfl
  have hf : f.Nullhomotopic :=
    ⟨y0, ⟨{ toContinuousMap := K, map_zero_left := hK0, map_one_left := hK1 }⟩⟩
  obtain ⟨u, hu⟩ := exists_continuous_closedBall_of_nullhomotopic
    (E := ℂ) (P := ℂ) (c := 0) (r := 1) (X := Y) hf
  let iso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
  let eBall : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨iso.symm (z : EuclideanSpace ℝ (Fin 2)), by
        rw [mem_closedBall_zero_iff, iso.symm.norm_map]
        exact mem_closedBall_zero_iff.mp z.property⟩,
      (iso.symm.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
        rw [mem_closedBall_zero_iff]
        change ‖iso.symm (z : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
        rw [iso.symm.norm_map]
        exact mem_closedBall_zero_iff.mp z.property)⟩
  let G : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y) := u.comp eBall
  let F : EuclideanSpace ℝ (Fin 2) → M := fun z =>
    if h : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then (G ⟨z, h⟩ : M) else γ 0
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).domRestrict F =
        fun z => (G z : M) := by
      funext z
      change (if h : (z : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 then
        (G ⟨z, h⟩ : M) else γ 0) = (G z : M)
      rw [dite_eq_left z.2]
    rw [hEq]
    exact continuous_subtype_val.comp G.continuous
  · intro z hz
    change (if h : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      (G ⟨z, h⟩ : M) else γ 0) ∈ Y
    rw [dite_eq_left hz]
    exact (G ⟨z, hz⟩).2
  · intro θ
    let w : Circle := Circle.exp (2 * Real.pi * θ)
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]
    have hz_iso : iso w = z := by
      ext i
      fin_cases i
      · simpa [iso, w, z, Complex.isometryOfOrthonormal_apply, Circle.coe_exp, mul_assoc]
          using Complex.exp_ofReal_mul_I_re (2 * Real.pi * θ)
      · simpa [iso, w, z, Complex.isometryOfOrthonormal_apply, Circle.coe_exp, mul_assoc]
          using Complex.exp_ofReal_mul_I_im (2 * Real.pi * θ)
    have hz_norm : ‖z‖ = 1 := by
      rw [← hz_iso, iso.norm_map, Circle.norm_coe]
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff]
      exact hz_norm.le
    have heCircle : eCircle (θ : AddCircle (1 : ℝ)) = w := by
      dsimp only [eCircle]
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      ring
    have hf_w : f w = γ θ := by
      change γbar (eCircle.symm w) = γ θ
      rw [← heCircle, eCircle.symm_apply_apply]
      rfl
    have hu_w (v : Circle) :
        u (ContinuousMap.inclusion Metric.sphere_subset_closedBall v) = f v := by
      exact congrArg (fun g : C(Metric.sphere (0 : ℂ) 1, Y) => g v) hu
    have hz_symm : (⟨iso.symm z, by
        rw [mem_closedBall_zero_iff, iso.symm.norm_map]
        exact hz_norm.le⟩ : Metric.closedBall (0 : ℂ) 1) =
        ContinuousMap.inclusion Metric.sphere_subset_closedBall w := by
      apply Subtype.ext
      change iso.symm z = (w : ℂ)
      rw [← hz_iso, iso.symm_apply_apply]
    change (if h : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      (G ⟨z, h⟩ : M) else γ 0) = γ θ
    rw [dite_eq_left hz_ball]
    change (u (eBall ⟨z, hz_ball⟩) : M) = γ θ
    rw [show eBall ⟨z, hz_ball⟩ = ⟨iso.symm z, by
        rw [mem_closedBall_zero_iff, iso.symm.norm_map]
        exact hz_norm.le⟩ from rfl]
    rw [hz_symm, hu_w w, hf_w]

end DifferentialGeometry.Topology
end
