module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphEdgeGroup
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphTagsScalar
public import DifferentialGeometry.Geometry.Fibration.FirstGraphPoint
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockDerivatives
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ t, NormedAddCommGroup (W t)]
  [∀ t, InnerProductSpace ℝ (W t)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Ep : Type*} [NormedAddCommGroup Ep] [NormedSpace ℝ Ep]

private theorem tcp05_plane_block_assembly
    {F : M → PiLp 2 (fun _ : κ => WithLp 2 (ℝ² × ℝ))} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, PiLp 2 (fun _ : κ => WithLp 2 (ℝ² × ℝ))) F x)
    {φ : κ → ℝ² → WithLp 2 (ℝ² × ℝ)} (hφ : ∀ t, Differentiable ℝ (φ t))
    (η : M → ℝ²) (R : ℝ) (A : Finset κ) {b : ℝ} (hb : 0 ≤ b)
    (ν : TangentSpace I x → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (hin : ∀ t ∈ A, ‖R⁻¹ • F x t - φ t (η x)‖ ≤ b ∧
      ∀ w, ‖R⁻¹ • mvfderiv I (fun y => F y t) x w -
        fderiv ℝ (φ t) (η x) (mvfderiv I η x w)‖ ≤ b * ν w)
    (hout : ∀ t, t ∉ A → R⁻¹ • F x t - φ t (η x) = 0 ∧
      ∀ w, R⁻¹ • mvfderiv I (fun y => F y t) x w -
        fderiv ℝ (φ t) (η x) (mvfderiv I η x w) = 0) :
    ‖R⁻¹ • F x - orthogonalBlocks φ (η x)‖ ≤ Real.sqrt (A.card : ℝ) * b ∧
      ∀ w, ‖R⁻¹ • mvfderiv I F x w - fderiv ℝ (orthogonalBlocks φ) (η x) (mvfderiv I η x w)‖ ≤
        Real.sqrt (A.card : ℝ) * (b * ν w) := by
  exact Analysis.orthogonalBlocks_approximation_le (κ := κ) (W := fun _ : κ => WithLp 2 (ℝ² × ℝ)) (E := E) (H := H)
    (I := I) (M := M) (Ep := ℝ²) (G := F) (x := x) hF hφ η R A hb ν hν hin hout

end Generic

section Budget

end Budget

section Scalar

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricN_TCP05A_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_TCP05A_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_TCP05A_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem globalBlockMap_slimBlock_close_sgpModelBlock
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (hΔ : 1 ≤ Δ) {i : X} (j : P.slim.finite_centres.toFinset) {x : X}
    (hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1)) (hs : 99 / 100 ≤ ρ j.1 / ρ i)
    (hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
    (ηi : X → ℝ²) (A₁ : ℝ² →L[ℝ] ℝ) (hA₁ : ‖A₁‖ ≤ 1) (c : ℝ)
    (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) {ε₀ : ℝ}
    (hval : |ρ j.1 / ρ i * (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x -
      A₁ (ηi x) - c| ≤ ε₀)
    (hder : ∀ w, |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3)
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x w -
        A₁ (mvfderiv 𝓘(ℝ, E3) ηi x w)| ≤ ε₀ * ν w)
    (hηi : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) ηi x w‖ ≤ 2 * ν w) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inr (.inl j)) -
        blockLift (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i) (A₁ (ηi x) + c))‖ ≤
        tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => globalBlockMap P P.zero y (.inr (.inl j))) x w -
        fderiv ℝ (fun a => blockLift (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i) (A₁ a + c)))
          (ηi x) (mvfderiv 𝓘(ℝ, E3) ηi x w)‖ ≤ (tcpBlockBound + tcpBlockBound * 2) * ε₀ * ν w := by
  have hri := hρ i
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hf : (fun y => globalBlockMap P P.zero y (.inr (.inl j))) =ᶠ[𝓝 x]
      fun y => ρ i • blockLift (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i)
        (ρ j.1 / ρ i * (P.slim.centre j.1 hj).coord y)) := by
    filter_upwards [slimFamilyOn_cutoff_eventuallyEq P hj hxj]
      with y hy
    exact globalBlockMap_slimBlock_eq P j hri hΔ0 hy
  have hℓ : 1 ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
  have hW (y : ℝ) := sgpModelBlock_derivative_bounds hℓ hs y
  have hsP : 50 * (sgpProfileBound + 1) ≤ tcpBlockBound := by
    linarith only [tcpBlockBound_ge.1, tcpProfileBound_spec.2.1]
  exact tg_scalar_tag ((contDiff_sgpModelBlock _ _).of_le (by simp))
    (fun y => (hW y).1.trans hsP) (fun y => (hW y).2.trans hsP) hri.ne' hf hcd A₁ hA₁ c ν hval
    hder hηi

theorem globalBlockMap_zeroBlock_close_zeroModelBlock
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (k : P.zero.finite_centres.toFinset) {x : X}
    (hs : 1 ≤ (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i)
    (hrd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
    (ηi : X → ℝ²) (A₁ : ℝ² →L[ℝ] ℝ) (hA₁ : ‖A₁‖ ≤ 1) (c : ℝ)
    (ν : TangentSpace 𝓘(ℝ, E3) x → ℝ) {ε₀ : ℝ}
    (hval : |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
      (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x - A₁ (ηi x) - c| ≤ ε₀)
    (hder : ∀ w, |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
      mvfderiv 𝓘(ℝ, E3) (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
        A₁ (mvfderiv 𝓘(ℝ, E3) ηi x w)| ≤ ε₀ * ν w)
    (hηi : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) ηi x w‖ ≤ 2 * ν w) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inr (.inr (.inr (.inl k)))) -
        blockLift (zeroModelBlock
          ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i) (A₁ (ηi x) + c))‖ ≤
        tcpBlockBound * ε₀ ∧
      ∀ w, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => globalBlockMap P P.zero y (.inr (.inr (.inr (.inl k))))) x w -
        fderiv ℝ (fun a => blockLift (zeroModelBlock
          ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i) (A₁ a + c)))
          (ηi x) (mvfderiv 𝓘(ℝ, E3) ηi x w)‖ ≤ (tcpBlockBound + tcpBlockBound * 2) * ε₀ * ν w := by
  have hri := hρ i
  have hf : (fun y => globalBlockMap P P.zero y
      (.inr (.inr (.inr (.inl k))))) =ᶠ[𝓝 x]
      fun y => ρ i • blockLift (zeroModelBlock
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i)
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial y)) :=
    Filter.Eventually.of_forall fun y => globalBlockMap_zeroBlock_eq P k hri y
  have hW (y : ℝ) := zeroModelBlock_derivative_bounds hs y
  have hzP : 50 * (zeroProfileBound + 1) ≤ tcpBlockBound := by
    linarith only [tcpBlockBound_ge.1, tcpProfileBound_spec.2.2.1]
  exact tg_scalar_tag ((contDiff_zeroModelBlock _).of_le (by simp))
    (fun y => (hW y).1.trans hzP) (fun y => (hW y).2.trans hzP) hri.ne' hf hrd A₁ hA₁ c ν hval
    hder hηi

end Scalar

section Cases

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricN_TCP05B_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_TCP05B_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_TCP05B_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem circleBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (j : P.circle.finite_centres.toFinset)
    (hji : j.1 ≠ i) (hjS : (.inl j : BlockTag P P.zero) ∈ S) {x : X}
    (hxi : x ∈ ball i (200 * ρ i)) (hxj : x ∈ ball j.1 (200 * ρ j.1))
    (hs : ρ j.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2) (hA : ‖Ac (.inl j)‖ ≤ 1)
    (hval : ‖(ρ j.1 / ρ i) • circleCoord P j.1
        ((Set.Finite.mem_toFinset _).mp j.2) x -
        Ac (.inl j) (circleCoord P i hi x) - cc (.inl j)‖ ≤ θ / 2)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ j.1 / ρ i) • mvfderiv 𝓘(ℝ, E3) (circleCoord P j.1
          ((Set.Finite.mem_toFinset _).mp j.2)) x w -
        Ac (.inl j) (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inl j) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j)
          (circleCoord P i hi x)‖ ≤ tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inl j)) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j) =
      fun a => scaledCutoffBlock (ρ j.1 / ρ i) (circleCutoffBump : ℝ² → ℝ)
        (Ac (.inl j) a + cc (.inl j)) := by
    simp only [modelComponent, hji, hjS, ite_false, ite_true]
  have h := globalBlockMap_circleBlock_close_scaledCutoffBlock P hi j hxj hxi hs (Ac (.inl j)) hA (cc (.inl j)) hval hder
  have hP := tcpProfileBound_spec.1
  have hPB : 50 * (tcpProfileBound + 1) ≤ tcpBlockBound := tcpBlockBound_ge.1
  have hb1 : 50 * (tcpProfileBound + 1) * (θ / 2) ≤ tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 1 / 2) hθ hΔ hΛ (by norm_num)
    have h2 : 50 * (tcpProfileBound + 1) * (θ / 2) ≤ 1 / 2 * tcpBlockBound * θ := by
      nlinarith only [mul_le_mul_of_nonneg_right hPB hθ]
    linarith only [this, h2]
  have hb2 : (50 * (tcpProfileBound + 1) + 50 * (tcpProfileBound + 1) * 2) * (θ / 2) ≤
      tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 3 / 2) hθ hΔ hΛ (by norm_num)
    have h2 : (50 * (tcpProfileBound + 1) + 50 * (tcpProfileBound + 1) * 2) * (θ / 2) ≤
        3 / 2 * tcpBlockBound * θ := by
      nlinarith only [mul_le_mul_of_nonneg_right hPB hθ]
    linarith only [this, h2]
  rw [hcomp]
  refine ⟨h.1.trans hb1, fun w => (h.2 w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)

open Classical in
theorem ownCircleBlock_modelComponent_eq
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (j : P.circle.finite_centres.toFinset)
    (hji : j.1 = i) {x : X} (hxi : x ∈ ball i (200 * ρ i))
    (h8 : ‖circleCoord P i hi x‖ ≤ 8) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inl j) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j)
          (circleCoord P i hi x)‖ ≤ tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inl j)) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inl j) =
      fun a => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ² × ℝ)) := by
    simp only [modelComponent, hji, ite_true]
  have hb := tcpTagBudget_nonneg hθ hΔ hΛ
  obtain ⟨h1, h2⟩ := globalBlockMap_ownCircle_eq P hi j hji hxi h8
  rw [hcomp]
  refine ⟨?_, fun w => ?_⟩
  · rw [h1, sub_self, norm_zero]
    exact hb
  · rw [h2 w, sub_self, norm_zero]
    exact mul_nonneg hb (Real.sqrt_nonneg _)

open Classical in
theorem slimBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (j : P.slim.finite_centres.toFinset)
    (hjS : (.inr (.inl j) : BlockTag P P.zero) ∈ S) {x : X}
    (hxi : x ∈ ball i (200 * ρ i)) (hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hs : 99 / 100 ≤ ρ j.1 / ρ i)
    (hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
    (hA : ‖A1 (.inr (.inl j))‖ ≤ 1)
    (hval : |ρ j.1 / ρ i * (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x -
      A1 (.inr (.inl j)) (circleCoord P i hi x) - c1 (.inr (.inl j))| ≤
        θ / 2)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x, |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3)
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x w -
        A1 (.inr (.inl j)) (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
        θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inr (.inl j)) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inr (.inl j))
          (circleCoord P i hi x)‖ ≤ tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inr (.inl j))) x w -
          fderiv ℝ
            (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ (.inr (.inl j)))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
      (.inr (.inl j)) = fun a => blockLift (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i)
        (A1 (.inr (.inl j)) a + c1 (.inr (.inl j)))) := by
    simp only [modelComponent, hjS, ite_true]
  have h := globalBlockMap_slimBlock_close_sgpModelBlock P hΔ j hxj hs hcd (circleCoord P i hi)
    (A1 (.inr (.inl j))) hA (c1 (.inr (.inl j))) _ hval hder
    (fun w => norm_mvfderiv_coord_le P hi hxi w)
  have hb1 : tcpBlockBound * (θ / 2) ≤ tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 1 / 2) hθ hΔ hΛ (by norm_num)
    linarith only [this]
  have hb2 : (tcpBlockBound + tcpBlockBound * 2) * (θ / 2) ≤ tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 3 / 2) hθ hΔ hΛ (by norm_num)
    linarith only [this]
  rw [hcomp]
  refine ⟨h.1.trans hb1, fun w => (h.2 w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)

open Classical in
theorem zeroBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (k : P.zero.finite_centres.toFinset)
    (hkS : (.inr (.inr (.inr (.inl k))) : BlockTag P P.zero) ∈ S) {x : X}
    (hxi : x ∈ ball i (200 * ρ i))
    (hs : 1 ≤ (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i)
    (hrd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
    (hA : ‖A1 (.inr (.inr (.inr (.inl k))))‖ ≤ 1)
    (hval : |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
      (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x -
        A1 (.inr (.inr (.inr (.inl k)))) (circleCoord P i hi x) -
        c1 (.inr (.inr (.inr (.inl k))))| ≤ θ / 2)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        mvfderiv 𝓘(ℝ, E3) (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
        A1 (.inr (.inr (.inr (.inl k))))
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
        θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inr (.inr (.inr (.inl k)))) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
          (.inr (.inr (.inr (.inl k)))) (circleCoord P i hi x)‖ ≤
        tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap P P.zero y
            (.inr (.inr (.inr (.inl k))))) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
              (.inr (.inr (.inr (.inl k)))))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
      (.inr (.inr (.inr (.inl k)))) = fun a => blockLift (zeroModelBlock
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i)
        (A1 (.inr (.inr (.inr (.inl k)))) a + c1 (.inr (.inr (.inr (.inl k)))))) := by
    simp only [modelComponent, hkS, ite_true]
  have h := globalBlockMap_zeroBlock_close_zeroModelBlock P k hs hrd (circleCoord P i hi)
    (A1 (.inr (.inr (.inr (.inl k))))) hA (c1 (.inr (.inr (.inr (.inl k))))) _ hval hder
    (fun w => norm_mvfderiv_coord_le P hi hxi w)
  have hb1 : tcpBlockBound * (θ / 2) ≤ tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 1 / 2) hθ hΔ hΛ (by norm_num)
    linarith only [this]
  have hb2 : (tcpBlockBound + tcpBlockBound * 2) * (θ / 2) ≤ tcpTagBudget θ Δ Λ := by
    have := tcpTagBudget_fixed (c := 3 / 2) hθ hΔ hΛ (by norm_num)
    linarith only [this]
  rw [hcomp]
  refine ⟨h.1.trans hb1, fun w => (h.2 w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)

open Classical in
theorem edgeBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (τf : X → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (j : P.edgeB.finite_centres.toFinset) (hj : j ∈ Se) {x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, P.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (P.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τf y / Δ))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se))
      (edgeInput P Se τf) x)
    (hval : ‖edgeInput P Se τf x -
      edgeModelInput P P.zero Se A1 c1 Bτ cτ
        (circleCoord P i hi x)‖ ≤ Real.sqrt ((Se.card : ℝ) + 1) * θ)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖mvfderiv 𝓘(ℝ, E3) (edgeInput P Se τf) x w -
        edgeLinear P P.zero Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        Real.sqrt ((Se.card : ℝ) + 1) * θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hbd : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖edgeLinear P P.zero Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        4 * Real.sqrt ((Se.card : ℝ) + 1) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inr (.inr (.inl j))) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
          (.inr (.inr (.inl j))) (circleCoord P i hi x)‖ ≤
        tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inr (.inr (.inl j)))) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
              (.inr (.inr (.inl j))))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
      (.inr (.inr (.inl j))) = fun a => blockLift (tcpNetwork Δ
        (fun k : Se => ρ k.1.1 / ρ i) (edgeModelInput P P.zero Se A1 c1 Bτ cτ a)
        (some ⟨j, hj⟩)) := by
    simp only [modelComponent, hj, ↓reduceDIte]
  have h := globalBlockMap_edgeBlock_close_networkBlock P P.zero Se τf A1 c1 Bτ cτ hΔ hx hcut hs hcard j hj
    hV (circleCoord P i hi) _ hval hder hbd
  have hb := tcpTagBudget_edge hθ hΔ hΛ (Nat.cast_nonneg Se.card) hcard
  rw [hcomp]
  refine ⟨h.1.trans hb.1, fun w => (h.2 w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb.2 (Real.sqrt_nonneg _)

open Classical in
theorem edgeMarkerBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (τf : X → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) {x : X}
    (hx : x ∈ ball i (10 * ρ i))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, P.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (P.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τf y / Δ))
    (hoff : ∀ y ∈ ball i (10 * ρ i), ∀ k ∉ Se, P.edgeB.cutoff k.1 y = 0)
    (hτm : ∀ y ∈ ball i (10 * ρ i),
      τf y = edgeHeight P y ∨
        (τf y = 0 ∧ edgeMarker P y = 0))
    (hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2)
    (hcard : (Se.card : ℝ) ≤ activeSupportBound)
    (hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se))
      (edgeInput P Se τf) x)
    (hval : ‖edgeInput P Se τf x -
      edgeModelInput P P.zero Se A1 c1 Bτ cτ
        (circleCoord P i hi x)‖ ≤ Real.sqrt ((Se.card : ℝ) + 1) * θ)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖mvfderiv 𝓘(ℝ, E3) (edgeInput P Se τf) x w -
        edgeLinear P P.zero Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        Real.sqrt ((Se.card : ℝ) + 1) * θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hbd : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖edgeLinear P P.zero Se A1 Bτ
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        4 * Real.sqrt ((Se.card : ℝ) + 1) * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (edgeMarkerBlockTag P P.zero) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
          (edgeMarkerBlockTag P P.zero) (circleCoord P i hi x)‖ ≤
        tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap P P.zero y
            (edgeMarkerBlockTag P P.zero)) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
              (edgeMarkerBlockTag P P.zero))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
      (edgeMarkerBlockTag P P.zero) = fun a => blockLift (tcpNetwork Δ
        (fun k : Se => ρ k.1.1 / ρ i) (edgeModelInput P P.zero Se A1 c1 Bτ cτ a)
        none) := rfl
  have h := globalBlockMap_edgeMarker_close_networkBlock P P.zero Se τf A1 c1 Bτ cτ hΔ hΛ hx hcut hoff
    hτm hs hcard hV (circleCoord P i hi) hval hder hbd
  have hb := tcpTagBudget_marker hθ hθ1 hΔ hΛ (Nat.cast_nonneg Se.card) hcard
  rw [hcomp]
  refine ⟨h.1.trans hb.1, fun w => (h.2 w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hb.2 (Real.sqrt_nonneg _)

open Classical in
theorem scaleBlock_modelComponent_close
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) {x : X} (hx : x ∈ ball i (10 * ρ i)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x
          (scaleBlockTag P P.zero) -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
          (scaleBlockTag P P.zero) (circleCoord P i hi x)‖ ≤
        tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap P P.zero y
            (scaleBlockTag P P.zero)) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
              (scaleBlockTag P P.zero))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hcomp : modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ
      (scaleBlockTag P P.zero) =
        fun _ => (WithLp.toLp 2 (0, 1) : WithLp 2 (ℝ² × ℝ)) := rfl
  have h := norm_scale_block_sub_le (hmetric := hmetric) P P.zero hΛ hx
  have hb := tcpTagBudget_scale hθ hΔ hΛ
  rw [hcomp]
  refine ⟨h.1.trans hb.1, fun w => ?_⟩
  rw [fderiv_const_apply, zero_apply, sub_zero]
  exact (h.2 w).trans (mul_le_mul_of_nonneg_right hb.2 (Real.sqrt_nonneg _))

open Classical in
theorem inactiveBlock_modelComponent_eq_zero
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ)
    (hown : ∀ j : P.circle.finite_centres.toFinset, j.1 = i →
      (.inl j : BlockTag P P.zero) ∈ S)
    (t : BlockTag P P.zero)
    (ht : t ∉ modelActiveTags P P.zero S Se) {x : X}
    (hx : x ∉ tsupport (blockCutoff P P.zero t)) :
    (ρ i)⁻¹ • globalBlockMap P P.zero x t -
        modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t
          (circleCoord P i hi x) = 0 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap P P.zero y t) x w -
          fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t)
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w) = 0 := by
  have hz := modelComponent_eq_zero_of_not_mem_modelActiveTags P P.zero i S Se Ac cc A1 c1 Bτ cτ hown t
    ht
  obtain ⟨h1, h2⟩ := block_eq_zero_of_notMem_tsupport P P.zero hx
  have h0 : (0 : ℝ² → WithLp 2 (ℝ² × ℝ)) = fun _ => 0 := rfl
  rw [hz, h0]
  refine ⟨?_, fun w => ?_⟩
  · rw [h1, smul_zero, sub_zero]
  · rw [h2 w, smul_zero, fderiv_const_apply, zero_apply, sub_zero]

end Cases

section Point

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricN_TCP05C_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_TCP05C_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_TCP05C_KA7_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem globalBlockMap_close_blockModelGraph
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (S : Finset (BlockTag P P.zero))
    (Se : Finset P.edgeB.finite_centres.toFinset)
    (Ac : BlockTag P P.zero → ℝ² →L[ℝ] ℝ²)
    (cc : BlockTag P P.zero → ℝ²)
    (A1 : BlockTag P P.zero → ℝ² →L[ℝ] ℝ)
    (c1 : BlockTag P P.zero → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (τf : X → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) {x : X}
    (hF : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : BlockTag P P.zero => ℝ²))
      (globalBlockMap P P.zero) x)
    (hx : x ∈ ball i (10 * ρ i)) (hxi : x ∈ ball i (200 * ρ i))
    (h8 : ‖circleCoord P i hi x‖ ≤ 8)
    (hown : ∀ j : P.circle.finite_centres.toFinset, j.1 = i →
      (.inl j : BlockTag P P.zero) ∈ S)
    (hSe : ∀ j : P.edgeB.finite_centres.toFinset,
      (.inr (.inr (.inl j)) : BlockTag P P.zero) ∉ S)
    (hC : ∀ j : P.circle.finite_centres.toFinset, j.1 ≠ i →
      (.inl j : BlockTag P P.zero) ∈ S →
      x ∈ ball j.1 (200 * ρ j.1) ∧ ρ j.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2 ∧ ‖Ac (.inl j)‖ ≤ 1 ∧
        ‖(ρ j.1 / ρ i) • circleCoord P j.1
            ((Set.Finite.mem_toFinset _).mp j.2) x -
          Ac (.inl j) (circleCoord P i hi x) - cc (.inl j)‖ ≤ θ / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(ρ j.1 / ρ i) • mvfderiv 𝓘(ℝ, E3) (circleCoord P j.1
              ((Set.Finite.mem_toFinset _).mp j.2)) x w -
            Ac (.inl j) (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
            θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hS : ∀ j : P.slim.finite_centres.toFinset,
      (.inr (.inl j) : BlockTag P P.zero) ∈ S →
      x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ 99 / 100 ≤ ρ j.1 / ρ i ∧
        MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
          (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x ∧
        ‖A1 (.inr (.inl j))‖ ≤ 1 ∧
        |ρ j.1 / ρ i * (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x -
          A1 (.inr (.inl j)) (circleCoord P i hi x) -
          c1 (.inr (.inl j))| ≤ θ / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x, |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3)
          (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x w -
            A1 (.inr (.inl j))
              (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
            θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hZ : ∀ k : P.zero.finite_centres.toFinset,
      (.inr (.inr (.inr (.inl k))) : BlockTag P P.zero) ∈ S →
      1 ≤ (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i ∧
        MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
        ‖A1 (.inr (.inr (.inr (.inl k))))‖ ≤ 1 ∧
        |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x -
            A1 (.inr (.inr (.inr (.inl k)))) (circleCoord P i hi x) -
            c1 (.inr (.inr (.inr (.inl k))))| ≤ θ / 2 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
            mvfderiv 𝓘(ℝ, E3) (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
            A1 (.inr (.inr (.inr (.inl k))))
              (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
            θ / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hE : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2 ∧ ‖A1 (.inr (.inr (.inl k.1)))‖ ≤ 2 ∧
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.edgeB.coord k.1.1) x ∧
      |P.edgeB.coord k.1.1 x - (A1 (.inr (.inr (.inl k.1)))
          (circleCoord P i hi x) + c1 (.inr (.inr (.inl k.1))))| ≤ θ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) (P.edgeB.coord k.1.1) x w -
        A1 (.inr (.inr (.inl k.1)))
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
        θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hτ : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ τf x ∧ ‖Bτ‖ ≤ 2 ∧
      |τf x - (Bτ (circleCoord P i hi x) + cτ)| ≤ θ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, |mvfderiv 𝓘(ℝ, E3) τf x w -
        Bτ (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)| ≤
        θ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    (hcut : ∀ y ∈ ball i (10 * ρ i), ∀ k ∈ Se, P.edgeB.cutoff k.1 y =
      edgeCoordinateProfile (P.edgeB.coord k.1 y / Δ) * edgeHeightProfile (τf y / Δ))
    (hoff : ∀ y ∈ ball i (10 * ρ i), ∀ k ∉ Se, P.edgeB.cutoff k.1 y = 0)
    (hτm : ∀ y ∈ ball i (10 * ρ i),
      τf y = edgeHeight P y ∨
        (τf y = 0 ∧ edgeMarker P y = 0))
    (hcard : (Se.card : ℝ) ≤ activeSupportBound)
    (hunlC : ∀ j : P.circle.finite_centres.toFinset, j.1 ≠ i →
      (.inl j : BlockTag P P.zero) ∉ S → x ∉ tsupport (P.circle.cutoff j.1))
    (hunlS : ∀ j : P.slim.finite_centres.toFinset,
      (.inr (.inl j) : BlockTag P P.zero) ∉ S → x ∉ tsupport (P.slim.cutoff j.1))
    (hunlZ : ∀ k : P.zero.finite_centres.toFinset,
      (.inr (.inr (.inr (.inl k))) : BlockTag P P.zero) ∉ S →
      x ∉ tsupport (blockCutoff P P.zero (.inr (.inr (.inr (.inl k)))))) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x -
        blockModelGraph P P.zero i S Se Ac cc A1 c1 Bτ cτ
          (circleCoord P i hi x)‖ ≤
        Real.sqrt ((modelActiveTags P P.zero S Se).card : ℝ) *
          tcpTagBudget θ Δ Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P P.zero) x w -
          fderiv ℝ (blockModelGraph P P.zero i S Se Ac cc A1 c1 Bτ cτ)
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          Real.sqrt ((modelActiveTags P P.zero S Se).card : ℝ) *
            (tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) := by
  have hb := tcpTagBudget_nonneg hθ hΔ hΛ
  have hφ : ∀ t, Differentiable ℝ
      (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t) := fun t =>
    (contDiff_modelComponent P P.zero
      i S Se Ac cc A1 c1 Bτ cτ t).differentiable (by simp)
  have hηb : ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w‖ ≤
      2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) :=
    fun w => norm_mvfderiv_coord_le P hi hxi w
  have hVs := contMDiffAt_edgeInput P Se τf hτ.1
    (fun k hk => (hE ⟨k, hk⟩).2.2.1)
  have hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Option Se))
      (edgeInput P Se τf) x := hVs.mdifferentiableAt (by simp)
  have hedge := edgeInput_close_edgeLinear_add_edgeOffset P P.zero Se τf A1 c1 Bτ
    cτ (circleCoord P i hi) _ (fun w => Real.sqrt_nonneg _) hθ hV
    (fun k => ⟨(hE k).2.2.2.1, (hE k).2.2.2.2⟩)
    ⟨hτ.2.2.1, hτ.2.2.2⟩ (fun k => (hE k).2.1) hτ.2.1 hηb
  obtain ⟨hcv, hcd, hcb⟩ := hedge
  have hs : ∀ k : Se, ρ k.1.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2 := fun k => (hE k).1
  have hin : ∀ t ∈ modelActiveTags P P.zero S Se,
      ‖(ρ i)⁻¹ • globalBlockMap P P.zero x t -
          modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t
            (circleCoord P i hi x)‖ ≤ tcpTagBudget θ Δ Λ ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => globalBlockMap P P.zero y t) x w -
            fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t)
              (circleCoord P i hi x)
              (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
    intro t ht
    rcases t with j | j | j | k | q
    · by_cases hji : j.1 = i
      · exact ownCircleBlock_modelComponent_eq P hi S Se Ac cc A1 c1 Bτ cτ hθ hΔ hΛ j hji hxi h8
      · have hjS : (.inl j : BlockTag P P.zero) ∈ S := by
          have h := ht
          simp only [modelActiveTags, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton] at h
          rcases h with (h | ⟨a, ha, hae⟩) | h
          · exact h
          · cases hae
          · rcases h with h | h <;> cases h
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC j hji hjS
        exact circleBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ hθ hΔ hΛ j hji hjS hxi h1 h2 h3
          h4 h5
    · have hjS : (.inr (.inl j) : BlockTag P P.zero) ∈ S := by
        have h := ht
        simp only [modelActiveTags, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at h
        rcases h with (h | ⟨a, ha, hae⟩) | h
        · exact h
        · cases hae
        · rcases h with h | h <;> cases h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS j hjS
      exact slimBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ hθ hΔ hΛ j hjS hxi h1 h2 h3 h4 h5 h6
    · have hj : j ∈ Se := by
        have h := ht
        simp only [modelActiveTags, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at h
        rcases h with (h | ⟨a, ha, hae⟩) | h
        · exact (hSe j h).elim
        · cases hae
          exact ha
        · rcases h with h | h <;> cases h
      exact edgeBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ τf hθ hΔ hΛ j hj hx hcut hs hcard hV
        hcv hcd hcb
    · have hkS : (.inr (.inr (.inr (.inl k))) : BlockTag P P.zero) ∈ S := by
        have h := ht
        simp only [modelActiveTags, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at h
        rcases h with (h | ⟨a, ha, hae⟩) | h
        · exact h
        · cases hae
        · rcases h with h | h <;> cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hZ k hkS
      exact zeroBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ hθ hΔ hΛ k hkS hxi h1 h2 h3 h4 h5
    · cases q
      · exact scaleBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ hθ hΔ hΛ hx
      · exact edgeMarkerBlock_modelComponent_close P hi S Se Ac cc A1 c1 Bτ cτ τf hθ hθ1 hΔ hΛ hx hcut hoff hτm
          hs hcard hV hcv hcd hcb
  have hout : ∀ t, t ∉ modelActiveTags P P.zero S Se →
      (ρ i)⁻¹ • globalBlockMap P P.zero x t -
          modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t
            (circleCoord P i hi x) = 0 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (fun y => globalBlockMap P P.zero y t) x w -
            fderiv ℝ (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ t)
              (circleCoord P i hi x)
              (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w) = 0 := by
    intro t ht
    have hnotS : t ∉ S := fun h =>
      ht (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    refine inactiveBlock_modelComponent_eq_zero (x := x) P hi S Se Ac cc A1 c1 Bτ cτ hown t ht ?_
    rcases t with j | j | j | k | q
    · have hji : j.1 ≠ i := fun h => hnotS (hown j h)
      exact hunlC j hji hnotS
    · exact hunlS j hnotS
    · have hj : j ∉ Se := fun h => ht (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hoff y hy j hj
    · exact hunlZ k hnotS
    · exfalso
      apply ht
      cases q
      · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl rfl))
      · exact Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
  dsimp only [blockModelGraph]
  refine ⟨?_, fun w => ?_⟩
  · have h := norm_le_of_active_blocks
      (V := fun _ : BlockTag P P.zero => WithLp 2 (ℝ² × ℝ))
      (b := tcpTagBudget θ Δ Λ)
      ((ρ i)⁻¹ • globalBlockMap P P.zero x -
        orthogonalBlocks (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ)
          (circleCoord P i hi x))
      (modelActiveTags P P.zero S Se) hb (fun t ht => ?_) (fun t ht => ?_)
    · exact h
    · rw [PiLp.sub_apply, PiLp.smul_apply]
      exact (hin t ht).1
    · rw [PiLp.sub_apply, PiLp.smul_apply]
      exact (hout t ht).1
  · have h := norm_le_of_active_blocks
      (V := fun _ : BlockTag P P.zero => WithLp 2 (ℝ² × ℝ))
      (b := tcpTagBudget θ Δ Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P P.zero) x w -
        fderiv ℝ (orthogonalBlocks
            (modelComponent P P.zero i S Se Ac cc A1 c1 Bτ cτ))
          (circleCoord P i hi x)
          (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w))
      (modelActiveTags P P.zero S Se)
      (mul_nonneg hb (Real.sqrt_nonneg ((ρ i)⁻¹ ^ 2 * g.inner x w w)))
      (fun t ht => ?_) (fun t ht => ?_)
    · exact h
    · rw [PiLp.sub_apply, PiLp.smul_apply, DifferentialGeometry.Analysis.mvfderiv_piLp_apply hF,
        DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφ]
      exact (hin t ht).2 w
    · rw [PiLp.sub_apply, PiLp.smul_apply, DifferentialGeometry.Analysis.mvfderiv_piLp_apply hF,
        DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφ]
      exact (hout t ht).2 w

end Point

end DifferentialGeometry.Geometry.Collapse
