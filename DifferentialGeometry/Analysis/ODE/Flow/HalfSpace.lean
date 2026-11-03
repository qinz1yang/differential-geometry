module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Topology.Manifold.BoundaryTransitionFlow

@[expose] public section

open Set Filter
open scoped ContDiff Manifold Topology
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.ODE

theorem exists_half_space_tangent_flow {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] (g : ℝ × G → ℝ × G)
    (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    (htan : ∀ z, z.1 = 0 → (g z).1 = 0) :
    ∃ ψ : ℝ → ℝ × G → ℝ × G,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × G)) 𝓘(ℝ, ℝ × G) ∞
        (fun p : ℝ × (ℝ × G) => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧
      (∀ x s t, ψ (s + t) x = ψ s (ψ t x)) ∧
      (∀ t, Function.Injective (ψ t)) ∧
      (∀ x t, HasDerivAt (fun s => ψ s x) (g (ψ t x)) t) ∧
      ∀ t x, 0 ≤ x.1 → 0 ≤ (ψ t x).1 := by
  let V : (z : ℝ × G) → TangentSpace 𝓘(ℝ, ℝ × G) z := g
  have hV : ContMDiff 𝓘(ℝ, ℝ × G) (𝓘(ℝ, ℝ × G)).tangent ∞
      (fun z : ℝ × G => (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, ℝ × G)) (ℝ × G))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hg
  let Φ := Diffeomorph.compactSupportFlow V hV hgK
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × G)) 𝓘(ℝ, ℝ × G) ∞
      (fun p : ℝ × (ℝ × G) => Φ p.1 p.2) :=
    Diffeomorph.contMDiff_compactSupportFlow V hV hgK
  refine ⟨fun t x => Φ t x, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change Φ 0 x = x
    rw [DFunLike.congr_fun (Diffeomorph.compactSupportFlow_zero V hV hgK) x]
    rfl
  · intro x s t
    have h := DFunLike.congr_fun (Diffeomorph.compactSupportFlow_add V hV hgK t s) x
    simpa only [Φ, Diffeomorph.coe_trans, Function.comp_apply, add_comm] using h
  · intro t
    exact (Diffeomorph.compactSupportFlow V hV hgK t).injective
  · intro x t
    have h := Diffeomorph.isMIntegralCurve_compactSupportFlow V hV hgK x t
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp h)
  · intro t x hx
    exact ((Diffeomorph.compactSupportFlow_halfSpace_mem_iff V hV hgK htan t x).2.1).mpr hx

theorem exists_local_flow_half_space_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (ℝ × E)} (hU : IsOpen U) {z : E} (hz : (0, z) ∈ U)
    {Φ : (ℝ × E) × ℝ → ℝ × E} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ (x, 0) = x) {f : ℝ × E → ℝ × E} (hf : Continuous f)
    (hder : ∀ (x : ℝ × E) (t : ℝ), HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t)
    (hpos : 0 < (f (0, z)).1) :
    ∃ W : Set (ℝ × E), IsOpen W ∧ (0, z) ∈ W ∧ W ⊆ U ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ W, 0 ≤ x.1 → ∀ t ∈ Icc (0 : ℝ) ε,
          Φ (x, t) ∈ U ∧ 0 ≤ (Φ (x, t)).1 ∧
          HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t ∧
          (0 < t → 0 < (Φ (x, t)).1) := by
  have hspeed : {x | 0 < (f x).1} ∈ 𝓝 ((0 : ℝ), z) :=
    (isOpen_lt continuous_const hf.fst).mem_nhds hpos
  have hstay : {p | Φ p ∈ U ∩ {x | 0 < (f x).1}} ∈ 𝓝 (((0 : ℝ), z), (0 : ℝ)) := by
    apply hΦ.continuous.continuousAt.preimage_mem_nhds
    rw [hzero]
    exact inter_mem (hU.mem_nhds hz) hspeed
  obtain ⟨B, hB, T, hT, hBT⟩ := mem_nhds_prod_iff.mp hstay
  obtain ⟨W, hWB, hW, hzW⟩ := mem_nhds_iff.mp (inter_mem hB (hU.mem_nhds hz))
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp hT
  let ε := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) ε,
      Φ (x, t) ∈ U ∩ {y | 0 < (f y).1} := by
    intro x hx t ht
    apply hBT ⟨(hWB hx).1, hrT ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp [ε] at ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨W, hW, hzW, fun x hx => (hWB hx).2, ε, hε, ?_⟩
  intro x hx hxpos t ht
  have hmono : StrictMonoOn (fun s => (Φ (x, s)).1) (Icc (0 : ℝ) ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).fst.continuousOn)
    intro s hs
    have hds := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hder x s)
    change HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, s))).1 s at hds
    change 0 < deriv (fun s => (Φ (x, s)).1) s
    rw [hds.deriv]
    exact (hsmall x hx s (interior_subset hs)).2
  have hn : 0 ≤ (Φ (x, t)).1 := by
    have hh := hmono.monotoneOn (show (0 : ℝ) ∈ Icc (0 : ℝ) ε from ⟨le_rfl, hε.le⟩) ht ht.1
    rw [hzero] at hh
    exact hxpos.trans hh
  refine ⟨(hsmall x hx t ht).1, hn, hder x t, ?_⟩
  intro htpos
  have hh := hmono (show (0 : ℝ) ∈ Icc (0 : ℝ) ε from ⟨le_rfl, hε.le⟩) ht htpos
  change (Φ (x, 0)).1 < (Φ (x, t)).1 at hh
  rw [hzero] at hh
  exact hxpos.trans_lt hh


end DifferentialGeometry.Analysis.ODE
