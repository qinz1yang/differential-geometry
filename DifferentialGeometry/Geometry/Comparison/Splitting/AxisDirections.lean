module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem dist_withLp_two_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f g : WithLp 2 (α × β)) :
    dist f g = Real.sqrt (dist f.fst g.fst ^ 2 + dist f.snd g.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

theorem dist_snd_le_dist_withLp_two {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (f g : WithLp 2 (α × β)) : dist f.snd g.snd ≤ dist f g := by
  rw [dist_withLp_two_prod]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (dist f.fst g.fst)]))

theorem dist_toLp_two_same_fst {W : Type*} [PseudoMetricSpace W] (t : ℝ) (a b : W) :
    dist (WithLp.toLp 2 (t, a)) (WithLp.toLp 2 (t, b)) = dist a b := by
  rw [dist_withLp_two_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq dist_nonneg]

theorem dist_toLp_two_fst_snd {W : Type*} [PseudoMetricSpace W] (f : WithLp 2 (ℝ × W)) (w : W) :
    dist f (WithLp.toLp 2 (f.fst, w)) = dist f.snd w := by
  rw [dist_withLp_two_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq dist_nonneg]

section Segment

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem dist_expMap_smul_eq_abs_of_mem_finiteMinimizingDirectionsTo [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {T : Set M} {q : M} {u : TangentSpace I q} (hu : u ∈ g.finiteMinimizingDirectionsTo T q)
    {a b : ℝ} (ha : a ∈ Icc 0 (infDist q T)) (hb : b ∈ Icc 0 (infDist q T)) :
    dist (g.expMap (⟨q, a • u⟩ : TangentBundle I M)) (g.expMap (⟨q, b • u⟩ : TangentBundle I M)) =
      |a - b| := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set d := infDist q T with hd
  set γ : ℝ → M := fun τ => g.expMap (⟨q, τ • u⟩ : TangentBundle I M) with hγ
  have hup : ∀ a b : ℝ, dist (γ a) (γ b) ≤ |b - a| := by
    intro a b
    have h := g.dist_expMap_smul_le_of_completeSpace hr1 hnorm u a b
    rwa [hu.1, Real.sqrt_one, one_mul] at h
  have hγ0 : γ 0 = q := by
    simp only [hγ, zero_smul]
    exact g.expMap_zero hr1 q
  have hdT : d ≤ dist q (γ d) := infDist_le_dist_of_mem hu.2
  have key : ∀ a b : ℝ, a ∈ Icc 0 d → b ∈ Icc 0 d → a ≤ b → b - a ≤ dist (γ a) (γ b) := by
    intro a b ha hb hab
    have h1 := hup 0 a
    have h2 := hup b d
    rw [hγ0, sub_zero, abs_of_nonneg ha.1] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr hb.2)] at h2
    have h3 := dist_triangle4 q (γ a) (γ b) (γ d)
    linarith
  change dist (γ a) (γ b) = |a - b|
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    refine le_antisymm ?_ (key a b ha hb hab)
    have h := hup a b
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), dist_comm]
    refine le_antisymm ?_ (key b a hb ha hab)
    have h := hup b a
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

end Segment

theorem eq_of_hasMFDerivAt_of_eqOn_Icc {E' H' N' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N']
    [ChartedSpace H' N'] {f₁ f₂ : ℝ → N'} {d : ℝ} (hd : 0 < d) (heq : EqOn f₁ f₂ (Icc 0 d))
    {v w : E'} (h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I' f₁ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) I' f₂ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) : v = w := by
  have h0 : (0 : ℝ) ∈ Icc 0 d := left_mem_Icc.mpr hd.le
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) d) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hd 0 h0)
  have h2' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I' f₁ (Icc 0 d) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    h₂.hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq h0)
  have h := congrArg (fun L : ℝ →L[ℝ] E' => L 1) (hU.eq h₁.hasMFDerivWithinAt h2')
  change (1 : ℝ →L[ℝ] ℝ) 1 • v = (1 : ℝ →L[ℝ] ℝ) 1 • w at h
  rwa [one_apply_eq_self, one_smul, one_smul] at h

theorem expMap_axisDirection_fst_eq {N W : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W] {r : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (z₀ : W) (x : N) (v : TangentSpace 𝓘(ℝ, E3) x)
    (hv : v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {p | p.snd = z₀}) x) :
    ∀ τ ∈ Icc (0 : ℝ) (infDist x (e ⁻¹' {p | p.snd = z₀})),
      (e (G.expMap (⟨x, τ • v⟩ : TangentBundle 𝓘(ℝ, E3) N))).fst = (e x).fst := by
  intro τ hτ
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set A : Set N := e ⁻¹' {p | p.snd = z₀} with hA
  set d : ℝ := infDist x A with hd
  set y : N := G.expMap (⟨x, d • v⟩ : TangentBundle 𝓘(ℝ, E3) N) with hy
  set z : N := G.expMap (⟨x, τ • v⟩ : TangentBundle 𝓘(ℝ, E3) N) with hz
  have hyA : (e y).snd = z₀ := hv.2
  have hxz : dist x z ≤ τ := (G.infDist_expMap_smul_le_finite hr hGnorm hv hτ).2
  have hzy : dist z y ≤ d - τ := by
    have h := G.dist_expMap_smul_le_of_completeSpace hr1 hGnorm v τ d
    rwa [hv.1, Real.sqrt_one, one_mul, abs_of_nonneg (by linarith [hτ.2])] at h
  have hdW : d ≤ dist (e x).snd z₀ := by
    have hmem : e.symm (WithLp.toLp 2 ((e x).fst, z₀)) ∈ A := by
      change (e (e.symm (WithLp.toLp 2 ((e x).fst, z₀)))).snd = z₀
      rw [e.apply_symm_apply]
      rfl
    calc d ≤ dist x (e.symm (WithLp.toLp 2 ((e x).fst, z₀))) := infDist_le_dist_of_mem hmem
      _ = dist (e x) (WithLp.toLp 2 ((e x).fst, z₀)) := by
          rw [← e.dist_eq, e.apply_symm_apply]
      _ = dist (e x).snd z₀ := dist_toLp_two_fst_snd (e x) z₀
  have hp : dist (e x).snd (e z).snd ≤ dist x z := by
    rw [← e.dist_eq x z]
    exact dist_snd_le_dist_withLp_two _ _
  have hq : dist (e z).snd z₀ ≤ dist z y := by
    rw [← e.dist_eq z y, ← hyA]
    exact dist_snd_le_dist_withLp_two _ _
  have htri := dist_triangle (e x).snd (e z).snd z₀
  have heq : dist x z = dist (e x).snd (e z).snd := le_antisymm (by linarith) hp
  have hsq := dist_withLp_two_prod (e x) (e z)
  rw [e.dist_eq x z, heq] at hsq
  have h2 := Real.sq_sqrt (by positivity :
    0 ≤ dist (e x).fst (e z).fst ^ 2 + dist (e x).snd (e z).snd ^ 2)
  rw [← hsq] at h2
  have hf : dist (e x).fst (e z).fst = 0 := by
    have h3 : dist (e x).fst (e z).fst ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp h3
  exact (dist_eq_zero.mp hf).symm

theorem axisMinimizingDirection_eq_mfderiv_horizontal {N W S : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W]
    [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r r' : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (κ : ContMDiffRiemannianMetric (𝓡 2) ((r' : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _)) (hr' : 2 ≤ r')
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (ψ : S ≃ᵢ W)
    (Θ : ℝ × S → N) (Θinv : N → ℝ × S) (hΘl : ∀ p, Θinv (Θ p) = p) (hΘr : ∀ x, Θ (Θinv x) = x)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) 2 Θ)
    (he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2))
    (s₀ : S) (t : ℝ) (s : S) (hs : s ≠ s₀) :
    ∀ v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {p | p.snd = ψ s₀}) (Θ (t, s)),
      ∃ u ∈ κ.finiteMinimizingDirectionsTo ({s₀} : Set S) s,
        v = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s) ((0 : ℝ), u) := by
  set A : Set N := e ⁻¹' {p | p.snd = ψ s₀} with hA
  set x : N := Θ (t, s) with hx
  set d : ℝ := infDist x A with hd
  intro v hv
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hr1' : 1 ≤ r' := one_le_two.trans hr'
  have neZero_LFR28R12 : NeZero (Module.finrank ℝ E2) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have hdomG : ∀ q, q ∈ G.geodesicFlowDomain := fun q => by
    rw [G.geodesicFlowDomain_eq_univ hr hGnorm]; exact mem_univ q
  have hdomκ : ∀ q, q ∈ κ.geodesicFlowDomain := fun q => by
    rw [κ.geodesicFlowDomain_eq_univ hr' hκnorm]; exact mem_univ q
  set c : ℝ → N := fun τ => G.expMap (⟨x, τ • v⟩ : TangentBundle 𝓘(ℝ, E3) N) with hc
  set σ : ℝ → S := fun τ => (Θinv (c τ)).2 with hσ
  have hd0 : 0 ≤ d := infDist_nonneg
  have hfst := expMap_axisDirection_fst_eq G hr hGnorm e (ψ s₀) x v hv
  have hex : e x = WithLp.toLp 2 (t, ψ s) := he (t, s)
  have hcΘ : ∀ τ ∈ Icc (0 : ℝ) d, c τ = Θ (t, σ τ) := by
    intro τ hτ
    have h1 : e (c τ) = WithLp.toLp 2 ((Θinv (c τ)).1, ψ (Θinv (c τ)).2) := by
      rw [← he, hΘr]
    have h2 : (Θinv (c τ)).1 = t := by
      have h3 := hfst τ hτ
      change (e (c τ)).fst = (e x).fst at h3
      rw [h1, hex] at h3
      exact h3
    calc c τ = Θ (Θinv (c τ)) := (hΘr _).symm
      _ = Θ (t, σ τ) := by rw [show Θinv (c τ) = (t, σ τ) from Prod.ext h2 rfl]
  have hslice : ∀ a b : S, dist (Θ (t, a)) (Θ (t, b)) = dist a b := by
    intro a b
    rw [← e.dist_eq, he, he, dist_toLp_two_same_fst, ψ.dist_eq]
  have hσseg : ∀ a ∈ Icc (0 : ℝ) d, ∀ b ∈ Icc (0 : ℝ) d, dist (σ a) (σ b) = |a - b| := by
    intro a ha b hb
    rw [← hslice, ← hcΘ a ha, ← hcΘ b hb]
    exact dist_expMap_smul_eq_abs_of_mem_finiteMinimizingDirectionsTo G hr hGnorm hv ha hb
  have hc0 : c 0 = x := by
    simp only [hc, zero_smul]
    exact G.expMap_zero hr1 x
  have hσ0 : σ 0 = s := by
    simp only [hσ, hc0, hx, hΘl]
  have hdmem : d ∈ Icc (0 : ℝ) d := ⟨hd0, le_rfl⟩
  have hσd : σ d = s₀ := by
    have h1 : (e (c d)).snd = ψ s₀ := hv.2
    rw [hcΘ d hdmem, he] at h1
    exact ψ.injective h1
  have hdist : dist s s₀ = d := by
    rw [← hσ0, ← hσd, hσseg 0 ⟨le_rfl, hd0⟩ d hdmem, zero_sub, abs_neg, abs_of_nonneg hd0]
  have hdpos : 0 < d := by
    rcases eq_or_lt_of_le hd0 with h | h
    · exact absurd (dist_eq_zero.mp (hdist.trans h.symm)) hs
    · exact h
  obtain ⟨u, hu1, hσexp⟩ := κ.exists_expMap_eq_of_segment hr' hκnorm hσseg
  rw [hσ0] at hu1 hσexp
  have hσflow : ∀ τ ∈ Icc (0 : ℝ) d, σ τ = (κ.geodesicFlow (⟨s, u⟩ : TangentBundle (𝓡 2) S) τ).proj :=
    fun τ hτ => (hσexp τ hτ).2.trans (κ.expMap_smul_eq_proj_geodesicFlow hr1' s u τ (hdomκ _))
  refine ⟨u, ⟨hu1, ?_⟩, ?_⟩
  · rw [infDist_singleton, hdist]
    exact mem_singleton_iff.mpr (((hσexp d hdmem).2).symm.trans hσd)
  · set p : TangentBundle (𝓡 2) S := ⟨s, u⟩ with hp
    have hD1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
      have hcflow : c = fun τ => (G.geodesicFlow (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E3) N) τ).proj :=
        funext fun τ => G.expMap_smul_eq_proj_geodesicFlow hr1 x v τ (hdomG _)
      rw [hcflow]
      exact (G.hasMFDerivAt_geodesicFlow_proj hr1 (hdomG _)).congr_mfderiv
        (by rw [G.geodesicFlow_zero hr1]; rfl)
    have hgeo : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => (κ.geodesicFlow p τ).proj) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight u) :=
      (κ.hasMFDerivAt_geodesicFlow_proj hr1' (hdomκ _)).congr_mfderiv
        (by rw [κ.geodesicFlow_zero hr1'])
    have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun τ => (t, (κ.geodesicFlow p τ).proj)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight u)) :=
      (hasMFDerivAt_const t (0 : ℝ)).prodMk hgeo
    have hpt : (t, (κ.geodesicFlow p 0).proj) = (t, s) := by
      rw [κ.geodesicFlow_zero hr1']
    have hΘd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, (κ.geodesicFlow p 0).proj)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s)) := by
      rw [hpt]
      exact (hΘ.mdifferentiableAt two_ne_zero).hasMFDerivAt
    have hD2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (fun τ => Θ (t, (κ.geodesicFlow p τ).proj)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s) ((0 : ℝ), u))) := by
      refine (hΘd.comp 0 hpair).congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s)
          ((0 : ℝ →L[ℝ] ℝ) 1, (1 : ℝ →L[ℝ] ℝ) 1 • u) =
        (1 : ℝ →L[ℝ] ℝ) 1 • mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s) ((0 : ℝ), u)
      rw [one_apply_eq_self, one_smul, one_smul, zero_apply]
    refine eq_of_hasMFDerivAt_of_eqOn_Icc (E' := E3) (I' := 𝓘(ℝ, E3)) hdpos
      (fun τ hτ => ?_) hD1 hD2
    rw [hcΘ τ hτ, hσflow τ hτ]

theorem inner_mfderiv_axisMinimizingDirection {N W S : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W]
    [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r r' : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (κ : ContMDiffRiemannianMetric (𝓡 2) ((r' : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _)) (hr' : 2 ≤ r')
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (ψ : S ≃ᵢ W)
    (Θ : ℝ × S → N) (Θinv : N → ℝ × S) (hΘl : ∀ p, Θinv (Θ p) = p) (hΘr : ∀ x, Θ (Θinv x) = x)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) 2 Θ)
    (he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    (s₀ : S) (t : ℝ) (s : S) (hs : s ≠ s₀) :
    ∀ v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {p | p.snd = ψ s₀}) (Θ (t, s)),
      ∃ u ∈ κ.finiteMinimizingDirectionsTo ({s₀} : Set S) s,
        ∀ (a : ℝ) (w : TangentSpace (𝓡 2) s),
          G.inner (Θ (t, s))
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s)
              ((a, w) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) (t, s))) v = κ.inner s w u := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := axisMinimizingDirection_eq_mfderiv_horizontal G hr hGnorm κ hr' hκnorm
    e ψ Θ Θinv hΘl hΘr hΘ he s₀ t s hs v hv
  refine ⟨u, hu, fun a w => ?_⟩
  rw [hpull (t, s) (a, w) ((0 : ℝ), u)]
  change a * 0 + κ.inner s w u = κ.inner s w u
  rw [mul_zero, zero_add]

end DifferentialGeometry.Geometry.Comparison
section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace DifferentialGeometry.Geometry.Comparison

theorem mfderiv_diffeomorph_apply_mfderiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {m : WithTop ℕ∞} (hm : m ≠ 0)
    (Θ : Diffeomorph I I' M M' m) (x : M') (X : TangentSpace I' x) :
    mfderiv I I' Θ (Θ.symm x) (mfderiv I' I Θ.symm x X) = X := by
  have hΘs : MDifferentiableAt I' I Θ.symm x := Θ.symm.mdifferentiable hm x
  have hΘ : MDifferentiableAt I I' Θ (Θ.symm x) := Θ.mdifferentiable hm (Θ.symm x)
  have hcomp : (Θ : M → M') ∘ (Θ.symm : M' → M) = id := funext Θ.apply_symm_apply
  have hchain := mfderiv_comp x hΘ hΘs
  rw [hcomp, mfderiv_id] at hchain
  have happ := congrArg (fun A : TangentSpace I' x →L[ℝ] TangentSpace I' x => A X) hchain.symm
  exact happ

end DifferentialGeometry.Geometry.Comparison

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

namespace DifferentialGeometry.Geometry.Comparison.Splitting

theorem mvfderiv_snd_comp_symm_mfderiv {m : WithTop ℕ∞} (hm : m ≠ 0)
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N m) {F : S → ℝ} (Δ : ℝ)
    (p : ℝ × S) (hF : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) F p.2) (Y : ℝ × E2) :
    mvfderiv 𝓘(ℝ, E3) (fun y => Δ * F (Θ.symm y).2) (Θ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p Y) =
      Δ * mvfderiv (𝓡 2) F p.2 Y.2 := by
  set g : ℝ × S → ℝ := fun q => Δ * F q.2 with hgdef
  have hg : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) g p
      (Δ • (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F p.2).comp (ContinuousLinearMap.snd ℝ ℝ E2)) :=
    (hF.hasMFDerivAt.comp p (hasMFDerivAt_snd p)).const_smul Δ
  have hsp : Θ.symm (Θ p) = p := Θ.symm_apply_apply p
  have hgd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (Θ.symm (Θ p)) := by
    rw [hsp]
    exact hg.mdifferentiableAt
  have hGN : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (g ∘ Θ.symm) (Θ p) :=
    hgd.comp (Θ p) (Θ.symm.mdifferentiable hm (Θ p))
  have hcomp : (g ∘ Θ.symm) ∘ Θ = g := funext fun q => by
    simp only [comp_apply, Θ.symm_apply_apply]
  have hchain := mfderiv_comp p hGN (Θ.mdifferentiable hm p)
  rw [hcomp, hg.mfderiv] at hchain
  have happ := congrArg (fun A : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p →L[ℝ] ℝ => A Y) hchain
  exact happ.symm

end DifferentialGeometry.Geometry.Comparison.Splitting

namespace DifferentialGeometry.Geometry.Comparison

theorem gradient_clause_of_product {N W S : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W]
    [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r r' : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (κ : ContMDiffRiemannianMetric (𝓡 2) ((r' : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _)) (hr' : 2 ≤ r')
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (ψ : S ≃ᵢ W) {m : WithTop ℕ∞} (hm : 2 ≤ m)
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N m)
    (he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    (s₀ : S) {F : S → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hF : ∀ s : S, 5 / 2 * Δ ≤ dist s s₀ → dist s s₀ ≤ 13 / 2 * Δ →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) F s ∧
        ∀ u ∈ κ.finiteMinimizingDirectionsTo ({s₀} : Set S) s, ∀ w : TangentSpace (𝓡 2) s,
          |Δ * mvfderiv (𝓡 2) F s w + κ.inner s u w| ≤ ε * Real.sqrt (κ.inner s w w)) :
    ∀ x : N, 5 / 2 * Δ ≤ dist (e x).snd (ψ s₀) → dist (e x).snd (ψ s₀) ≤ 13 / 2 * Δ →
      ∀ v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {z | z.snd = ψ s₀}) x,
        ∀ X : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3) (fun y => Δ * F (Θ.symm y).2) x X + G.inner x v X| ≤
            ε * Real.sqrt (G.inner x X X) := by
  intro x hx1 hx2 v hv X
  obtain ⟨p, rfl⟩ : ∃ p, Θ p = x := ⟨Θ.symm x, Θ.apply_symm_apply x⟩
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hsnd : (e (Θ p)).snd = ψ p.2 := by rw [he p]; rfl
  have hdist : dist (e (Θ p)).snd (ψ s₀) = dist p.2 s₀ := by rw [hsnd, ψ.dist_eq]
  rw [hdist] at hx1 hx2
  have hs : p.2 ≠ s₀ := by
    intro h
    rw [h, dist_self] at hx1
    linarith
  obtain ⟨hFd, hFg⟩ := hF p.2 hx1 hx2
  have hΘ2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) 2 Θ := Θ.contMDiff.of_le hm
  have hpp : Θ (p.1, p.2) = Θ p := rfl
  rw [← hpp] at hv
  obtain ⟨u, hu, hinner⟩ := inner_mfderiv_axisMinimizingDirection G hr hGnorm κ hr' hκnorm e ψ
    Θ Θ.symm Θ.symm_apply_apply Θ.apply_symm_apply hΘ2 he hpull s₀ p.1 p.2 hs v hv
  set Y : ℝ × E2 := mfderiv 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Θ.symm (Θ p) X with hYdef
  have hXY : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p Y = X := by
    have h := mfderiv_diffeomorph_apply_mfderiv_symm hm0 Θ (Θ p) X
    rw [Θ.symm_apply_apply] at h
    exact h
  have hd : mvfderiv 𝓘(ℝ, E3) (fun y => Δ * F (Θ.symm y).2) (Θ p) X =
      Δ * mvfderiv (𝓡 2) F p.2 Y.2 := by
    rw [← DifferentialGeometry.Geometry.Comparison.Splitting.mvfderiv_snd_comp_symm_mfderiv hm0 Θ Δ p hFd Y, hXY]
  have hi : G.inner (Θ p) v X = κ.inner p.2 u Y.2 := by
    rw [G.symm, ← hXY]
    exact (hinner Y.1 Y.2).trans (κ.symm _ _ _)
  have hn : κ.inner p.2 Y.2 Y.2 ≤ G.inner (Θ p) X X := by
    rw [← hXY, hpull p Y Y]
    nlinarith [mul_self_nonneg Y.1]
  rw [hd, hi]
  exact (hFg u hu Y.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hε)

theorem gradient_clause_of_rescaled {S : Type} [mS : MetricSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] {n : ℕ∞ω}
    (κ κΔ : ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : S → Type _))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hκΔ : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), κΔ.inner x v w = Δ⁻¹ ^ 2 * κ.inner x v w)
    (htrans : ∀ (Y : Set S) (s : S) (u : TangentSpace (𝓡 2) s),
      u ∈ κ.finiteMinimizingDirectionsTo Y s →
        letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
        Δ • u ∈ κΔ.finiteMinimizingDirectionsTo Y s)
    (s₀ s : S) {F : S → ℝ} {ε : ℝ}
    (hgrad : letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
      ∀ u ∈ κΔ.finiteMinimizingDirectionsTo ({s₀} : Set S) s, ∀ w : TangentSpace (𝓡 2) s,
        |mvfderiv (𝓡 2) F s w + κΔ.inner s u w| ≤ ε * Real.sqrt (κΔ.inner s w w)) :
    ∀ u ∈ κ.finiteMinimizingDirectionsTo ({s₀} : Set S) s, ∀ w : TangentSpace (𝓡 2) s,
      |Δ * mvfderiv (𝓡 2) F s w + κ.inner s u w| ≤ ε * Real.sqrt (κ.inner s w w) := by
  intro u hu w
  have h := hgrad (Δ • u) (htrans {s₀} s u hu) w
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have h1 : κΔ.inner s (Δ • u) w = Δ⁻¹ * κ.inner s u w := by
    rw [hκΔ, map_smul, smul_apply, smul_eq_mul]
    field_simp
  have h2 : Real.sqrt (κΔ.inner s w w) = Δ⁻¹ * Real.sqrt (κ.inner s w w) := by
    rw [hκΔ, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h1, h2] at h
  have h3 : Δ * mvfderiv (𝓡 2) F s w + κ.inner s u w =
      Δ * (mvfderiv (𝓡 2) F s w + Δ⁻¹ * κ.inner s u w) := by
    field_simp
  rw [h3, abs_mul, abs_of_pos hΔ]
  calc Δ * |mvfderiv (𝓡 2) F s w + Δ⁻¹ * κ.inner s u w|
      ≤ Δ * (ε * (Δ⁻¹ * Real.sqrt (κ.inner s w w))) :=
        mul_le_mul_of_nonneg_left h hΔ.le
    _ = ε * Real.sqrt (κ.inner s w w) := by field_simp


theorem gradient_clause_of_rescaled_product {N W S : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [MetricSpace W]
    [mS : MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [CompleteSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {r r' : ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((r : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _)) (hr : 2 ≤ r)
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (κ κΔ : ContMDiffRiemannianMetric (𝓡 2) ((r' : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _)) (hr' : 2 ≤ r')
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) (ψ : S ≃ᵢ W) {m : WithTop ℕ∞} (hm : 2 ≤ m)
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N m)
    (he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hκΔ : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), κΔ.inner x v w = Δ⁻¹ ^ 2 * κ.inner x v w)
    (htrans : ∀ (Y : Set S) (s : S) (u : TangentSpace (𝓡 2) s),
      u ∈ κ.finiteMinimizingDirectionsTo Y s →
        letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
        Δ • u ∈ κΔ.finiteMinimizingDirectionsTo Y s)
    (s₀ : S) {F : S → ℝ} {OF : Set S} {ε : ℝ} (hε : 0 ≤ ε) (hOFo : IsOpen OF)
    (hOF : letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
      {x | 3 / 4 ≤ dist x s₀ ∧ dist x s₀ ≤ 91 / 10} ⊆ OF)
    (hFs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ F OF)
    (hgrad : letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ)
      ∀ x ∈ OF, ∀ v ∈ κΔ.finiteMinimizingDirectionsTo ({s₀} : Set S) x,
        ∀ w : TangentSpace (𝓡 2) x,
          |mvfderiv (𝓡 2) F x w + κΔ.inner x v w| ≤ ε * Real.sqrt (κΔ.inner x w w)) :
    ∀ x : N, |(e x).fst| ≤ 10 * Δ → 5 / 2 * Δ ≤ dist (e x).snd (ψ s₀) →
      dist (e x).snd (ψ s₀) ≤ 13 / 2 * Δ →
      ∀ v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {z | z.snd = ψ s₀}) x,
        ∀ X : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3) (fun y => Δ * F (Θ.symm y).2) x X + G.inner x v X| ≤
            ε * Real.sqrt (G.inner x X X) := by
  have hF : ∀ s : S, 5 / 2 * Δ ≤ dist s s₀ → dist s s₀ ≤ 13 / 2 * Δ →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) F s ∧
        ∀ u ∈ κ.finiteMinimizingDirectionsTo ({s₀} : Set S) s, ∀ w : TangentSpace (𝓡 2) s,
          |Δ * mvfderiv (𝓡 2) F s w + κ.inner s u w| ≤ ε * Real.sqrt (κ.inner s w w) := by
    intro s h1 h2
    have hsO : s ∈ OF := by
      apply hOF
      have hd : Δ⁻¹ * dist s s₀ ∈ Icc (5 / 2 : ℝ) (13 / 2) := by
        constructor
        · rw [le_inv_mul_iff₀ hΔ]
          linarith
        · rw [inv_mul_le_iff₀ hΔ]
          linarith
      have hl : (3 / 4 : ℝ) ≤ Δ⁻¹ * dist s s₀ := le_trans (by norm_num) hd.1
      have hu : Δ⁻¹ * dist s s₀ ≤ 91 / 10 := le_trans hd.2 (by norm_num)
      exact ⟨hl, hu⟩
    refine ⟨((hFs s hsO).contMDiffAt (hOFo.mem_nhds hsO)).mdifferentiableAt (by simp), ?_⟩
    exact gradient_clause_of_rescaled κ κΔ hΔ hκΔ htrans s₀ s (hgrad s hsO)
  intro x _ h1 h2
  exact gradient_clause_of_product G hr hGnorm κ hr' hκnorm e ψ hm Θ he hpull s₀ hΔ
    hε hF x h1 h2

end DifferentialGeometry.Geometry.Comparison
end
end
