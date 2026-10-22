import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.TietzeExtension
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import DifferentialGeometry.Topology.Morse.Attachment.ModelCell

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
  have h1 : γ 1 = γ 0 := by simpa using hper 0
  let y0 : Y := ⟨γ 0, hγY 0⟩
  let L : Path y0 y0 :=
    { toFun := fun t => ⟨γ t, hγY t⟩
      continuous_toFun := (hγ.comp continuous_subtype_val).subtype_mk _
      source' := by ext; simp [y0]
      target' := by ext; simp [y0, h1] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L (Path.refl y0)
  let H' : unitInterval × unitInterval → M := fun p => (H p : M)
  have hH'c : Continuous H' := continuous_subtype_val.comp H.continuous
  have hH'Y : ∀ p, H' p ∈ Y := fun p => (H p).2
  have hH'0 : ∀ t : unitInterval, H' (0, t) = γ t := fun t => by
    have := H.apply_zero t
    exact congrArg Subtype.val this
  have hH'1 : ∀ t : unitInterval, H' (1, t) = γ 0 := fun t => by
    have := H.apply_one t
    exact congrArg Subtype.val this
  have hH'src : ∀ s : unitInterval, H' (s, 0) = γ 0 := fun s => congrArg Subtype.val (H.source s)
  have hH'tgt : ∀ s : unitInterval, H' (s, 1) = γ 0 := fun s => congrArg Subtype.val (H.target s)
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]
  have hnorm2 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = √(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hcn : ∀ t, ‖c t‖ = 1 := by
    intro t
    rw [hnorm2]
    simp [c]
  have hcc : Continuous c := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun a : ℝ => Real.cos (2 * Real.pi * a)
      fun_prop
    · change Continuous fun a : ℝ => Real.sin (2 * Real.pi * a)
      fun_prop
  have hcper : ∀ t, c (Int.fract t) = c t := by
    intro t
    have e : 2 * Real.pi * Int.fract t = 2 * Real.pi * t - (⌊t⌋ : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]; ring
    simp only [c, e, Real.cos_periodic.sub_int_mul_eq, Real.sin_periodic.sub_int_mul_eq]
  let P : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
    (1 - (p.1 : ℝ)) • c p.2
  have hPn : ∀ p, ‖P p‖ = 1 - (p.1 : ℝ) := by
    intro p
    simp only [P, norm_smul, hcn, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [unitInterval.le_one p.1])
  have hPball : ∀ p, P p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, hPn]
    linarith [unitInterval.nonneg p.1]
  let P' : unitInterval × unitInterval → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun p => ⟨P p, hPball p⟩
  have hPc : Continuous P := by
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcc.comp (continuous_subtype_val.comp continuous_snd))
  have hP'c : Continuous P' := hPc.subtype_mk _
  have hP'surj : Function.Surjective P' := by
    rintro ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hz
    by_cases hz0 : z = 0
    · refine ⟨(1, 0), Subtype.ext ?_⟩
      simp [P', P, hz0]
    · let w : ℂ := ⟨z.ofLp 0, z.ofLp 1⟩
      have hwn : ‖w‖ = ‖z‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hnorm2]
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hwn
        linarith
      let t : ℝ := Int.fract (Complex.arg w / (2 * Real.pi))
      have ht : c t = c (Complex.arg w / (2 * Real.pi)) := hcper _
      have hcos : Real.cos (2 * Real.pi * t) = z.ofLp 0 / ‖z‖ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) ht
        simp only [c] at this
        simp only [Matrix.cons_val_zero] at this
        rw [this, mul_div_cancel₀ _ (by positivity), Complex.cos_arg hw0, hwn]
      have hsin : Real.sin (2 * Real.pi * t) = z.ofLp 1 / ‖z‖ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) ht
        simp only [c] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
        rw [this, mul_div_cancel₀ _ (by positivity), Complex.sin_arg, hwn]
      refine ⟨(⟨1 - ‖z‖, by constructor <;> linarith⟩,
        ⟨t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩), Subtype.ext ?_⟩
      ext i
      fin_cases i
      · simp only [P', P, c, sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hcos]; field_simp
      · simp only [P', P, c, sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hsin]; field_simp
  have hfib : ∀ p q, P p = P q → H' p = H' q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hpq
    have hss : s = s' := by
      have := congrArg norm hpq
      rw [hPn, hPn] at this
      exact Subtype.ext (by simpa using this)
    subst hss
    by_cases hs1 : (s : ℝ) = 1
    · have : s = 1 := Subtype.ext hs1
      subst this
      rw [hH'1, hH'1]
    · have hne : (1 - (s : ℝ)) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
      have hct : c t = c t' := smul_right_injective _ hne hpq
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) hct
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hct
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc0 hc1)
      have hk' : (t : ℝ) - t' = k := by
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        apply mul_left_cancel₀ hpi
        linarith
      have ht0 := unitInterval.nonneg t
      have ht1 := unitInterval.le_one t
      have ht0' := unitInterval.nonneg t'
      have ht1' := unitInterval.le_one t'
      have hkl : (-1 : ℝ) ≤ k := by linarith
      have hku : (k : ℝ) ≤ 1 := by linarith
      have hkl' : (-1 : ℤ) ≤ k := by exact_mod_cast hkl
      have hku' : k ≤ 1 := by exact_mod_cast hku
      obtain hk0 | hk0 | hk0 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      · subst hk0
        have e1 : t = 0 := Subtype.ext (by push_cast at hk'; change (t : ℝ) = 0; linarith)
        have e2 : t' = 1 := Subtype.ext (by push_cast at hk'; change (t' : ℝ) = 1; linarith)
        subst e1 e2
        rw [hH'src, hH'tgt]
      · subst hk0
        have : t = t' := Subtype.ext (by push_cast at hk'; linarith)
        rw [this]
      · subst hk0
        have e1 : t = 1 := Subtype.ext (by push_cast at hk'; change (t : ℝ) = 1; linarith)
        have e2 : t' = 0 := Subtype.ext (by push_cast at hk'; change (t' : ℝ) = 0; linarith)
        subst e1 e2
        rw [hH'src, hH'tgt]
  have hq : Topology.IsQuotientMap P' := hP'c.isClosedMap.isQuotientMap hP'c hP'surj
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M :=
    fun x => H' (Classical.choose (hP'surj x))
  have hg : ∀ p, g (P' p) = H' p := fun p =>
    hfib _ _ (congrArg Subtype.val (Classical.choose_spec (hP'surj (P' p))))
  have hgc : Continuous g := by
    rw [hq.continuous_iff]
    have : g ∘ P' = H' := funext hg
    rw [this]
    exact hH'c
  have hgY : ∀ x, g x ∈ Y := fun x => hH'Y _
  refine ⟨fun z => if h : z ∈ Metric.closedBall 0 1 then g ⟨z, h⟩ else γ 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hgc using 1
    funext x
    change (if h : (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 then g ⟨x, h⟩
      else γ 0) = g x
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  · intro z hz
    simp only [hz, dite_true]
    exact hgY _
  · intro θ
    have hmem : c θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, hcn]
    have hθ : (⟨c θ, hmem⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        P' (0, ⟨Int.fract θ, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) := by
      apply Subtype.ext
      simp [P', P, hcper]
    change (if h : c θ ∈ Metric.closedBall 0 1 then g ⟨c θ, h⟩ else γ 0) = γ θ
    split_ifs
    rw [hθ, hg, hH'0]
    have e : θ = Int.fract θ + (⌊θ⌋ : ℤ) * 1 := by rw [Int.fract]; ring
    conv_rhs => rw [e]
    exact ((show Function.Periodic γ 1 from hper).int_mul _ _).symm

end DifferentialGeometry.Topology
end
