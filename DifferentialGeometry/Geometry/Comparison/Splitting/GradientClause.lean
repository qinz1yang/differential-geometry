module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Comparison.Splitting.AxisDirections
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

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

namespace DifferentialGeometry.Geometry.Collapse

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

end DifferentialGeometry.Geometry.Collapse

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
    rw [← DifferentialGeometry.Geometry.Collapse.mvfderiv_snd_comp_symm_mfderiv hm0 Θ Δ p hFd Y, hXY]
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
