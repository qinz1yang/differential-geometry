module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalFlowMarginTransport
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalFlowMap
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalParamBundle
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulBaseSurface
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulTube
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Metric.Pullback.TransportedCarrier

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Topology (TransportedCarrier)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, AddCommMonoid (V s)]
  [∀ s, Module ℝ (V s)] [∀ s, TopologicalSpace (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)]

variable {r : ℕ∞}

theorem inner_le_carrierMargin
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : TotalSpace F V ≃ₘ^((r - (2 : ℕ∞) : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I⟯ M)
    [RiemannianBundle (fun y : TransportedCarrier e.toHomeomorph =>
      TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y)]
    [IsRiemannianManifold (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TransportedCarrier e.toHomeomorph)]
    {r' : ℕ∞} (hr' : 2 ≤ r') (hmn : ((r' : ℕ∞ω) + 1) ≤ (r : ℕ∞ω) + 1)
    (hmr : ((r' : ℕ∞ω) + 1) + 1 ≤ ((r - 2 : ℕ∞) : ℕ∞ω))
    (hGnorm : ∀ (y : TransportedCarrier e.toHomeomorph)
      (w : TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((DifferentialGeometry.Geometry.Metric.Pullback.metric e g hmn hmr).inner y w w)))
    (X : (x : M) → TangentSpace I x)
    (W : (y : TransportedCarrier e.toHomeomorph) → TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y)
    (hWX : ∀ y, mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I (TransportedCarrier.identity e) y (W y) =
      X y.point)
    (p : M) {A₂ : ℝ}
    (hXp : ∀ q, A₂ ≤ dist p q → ∀ u ∈ g.finiteMinimizingDirectionsTo {p} q,
      g.inner q (X q) u ≤ -(1 / 4)) :
    ∀ y : TransportedCarrier e.toHomeomorph, A₂ ≤ dist (⟨p⟩ : TransportedCarrier e.toHomeomorph) y →
      ∀ v ∈ (DifferentialGeometry.Geometry.Metric.Pullback.metric e g hmn hmr).finiteMinimizingDirectionsTo
        {(⟨p⟩ : TransportedCarrier e.toHomeomorph)} y,
        (DifferentialGeometry.Geometry.Metric.Pullback.metric e g hmn hmr).inner y (W y) v ≤ -(1 / 4) := by
  have hk : ((r - 2 : ℕ∞) : ℕ∞ω) ≠ 0 := by
    intro h0
    have h1 : (r - 2 : ℕ∞) = 0 := by exact_mod_cast h0
    have h2 : r ≤ 2 := tsub_eq_zero_iff_le.mp h1
    exact absurd (hr.trans h2) (by decide)
  have hFi : Isometry (TransportedCarrier.identity e) :=
    Isometry.of_dist_eq fun _ _ => rfl
  exact inner_le_of_finiteMinimizingDirectionsTo_of_isometry g (le_trans (by norm_num) hr) hnorm
    (DifferentialGeometry.Geometry.Metric.Pullback.metric e g hmn hmr) hr' hGnorm
    (fun y => (TransportedCarrier.identity e).mdifferentiable hk y) hFi
    (fun y v w => DifferentialGeometry.Geometry.Metric.Pullback.metric_inner e g hmn hmr y v w) X W hWX ⟨p⟩ hXp

end Carrier

section Interface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem cms3flow2_finiteMinimizingDirectionsTo_map
    {N' M : Type*} [MetricSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    [RiemannianBundle (fun x : N' => TangentSpace I x)] [IsRiemannianManifold I N']
    [CompleteSpace N']
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
    {r' r : ℕ∞} (hr' : 2 ≤ r') (hr : 2 ≤ r)
    (G' : ContMDiffRiemannianMetric I ((r' : ℕ∞ω) + 1) E (TangentSpace I : N' → Type _))
    (hG'norm : ∀ (x : N') (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G'.inner x w w)))
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hgnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (κ : N' → M) (hκ : ContMDiff I I 1 κ) (hκd : ∀ x y, dist (κ x) (κ y) = dist x y)
    (hκG : ∀ (y : N') (v w : TangentSpace I y),
      G'.inner y v w = g.inner (κ y) (mfderiv I I κ y v) (mfderiv I I κ y w))
    (T : Set N') (y : N') (v : TangentSpace I y) (hv : v ∈ G'.finiteMinimizingDirectionsTo T y) :
    mfderiv I I κ y v ∈ g.finiteMinimizingDirectionsTo (κ '' T) (κ y) :=
  DifferentialGeometry.Geometry.Exponential.mfderiv_mem_finiteMinimizingDirectionsTo_of_isometry g hr hgnorm G' hr'
    hG'norm (fun z => (hκ z).mdifferentiableAt one_ne_zero) (Isometry.of_dist_eq hκd) hκG hv

end Interface

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul (embeddedSliceChartedSpace)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

section Radius

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

theorem exists_finite_normalFlowMap_tube_radius [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0)
    {ε : ℝ} (hε : 0 < ε) (ψ : M → TangentBundle I M)
    (hψs : ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε})
    (hψ : ∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
      Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S)
    (hψexp : ∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
      ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd))
    (hdS : ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
      {x | 0 < infDist x S ∧ infDist x S < ε})
    (b : B → M) (hbinj : Injective b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x)
    (ι : TotalSpace F V → TangentBundle I M)
    (hι : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ι)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    (hιν : ∀ z, ι z ∈ normalSetFinite g S)
    (hιonto : ∀ v ∈ normalSetFinite g S, ∃ z, ι z = v) (p : M) :
    ∃ (φ : ℝ → M → M) (ℓ : ℝ),
      0 < ℓ ∧ ∃ e : TotalSpace F V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I⟯ M,
        range (fun s : B => e ⟨s, 0⟩) = S ∧
        (∀ x, infDist x S ≤ ℓ → ‖(e.symm x).2‖ = infDist x S) ∧
        ∀ x, ℓ ≤ infDist x S →
          ‖(e.symm x).2‖ = ℓ - Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ ∧
            ℓ ≤ ‖(e.symm x).2‖ := by
  obtain ⟨-, φ, ℓ, -, δ, -, hℓ, -, hδ, -, hℓε, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e, he0,
    -, -, -, heinner, heouter, -⟩ := exists_finite_normalFlowMap_tube g hr hnorm hsec hSc hSne
      hout hε ψ hψs hψ hψexp hdS b hbinj hbS hbinv ι hι hιb hιlin hιnorm hιν hιonto p
  have hrad : ∀ x, infDist x S ≤ ℓ → ‖(e.symm x).2‖ = infDist x S := by
    intro x hx
    have hxε : infDist x S < ε := by linarith
    have h := hιnorm (e.symm x)
    rw [heinner x hx] at h
    rw [← (hψ x hxε).2.2, h, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨φ, ℓ, hℓ, e, ?_, hrad, fun x hx => ?_⟩
  · rw [← hbS]
    exact congrArg range (funext he0)
  · obtain ⟨hτ0, hl, hsymm⟩ := heouter x hx
    set τ := Topology.Flow.FlowBand.hittingTime φ (fun y => infDist y S) x ℓ with hτ
    have h4 : ‖(e.symm x).2‖ = ‖((ℓ - τ) / ℓ) • (e.symm (φ τ x)).2‖ := by rw [hsymm]
    have hpos : 0 ≤ (ℓ - τ) / ℓ := div_nonneg (by linarith) hℓ.le
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hrad _ hl.le, hl,
      div_mul_cancel₀ _ hℓ.ne']
    exact ⟨rfl, by linarith⟩

end Radius

theorem exists_finite_normalFlowMap_surface [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 3) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ relBoundaryOfOrder I (r : ℕ∞ω) S = ∅ ∧
      (maxSliceDimOfOrder I (r : ℕ∞ω) S = 2 →
        ∃ (Shat : Set M) (hShat : IsEmbeddedSlice I 2 Shat),
          let _ := embeddedSliceChartedSpace hShat
          ∃ (V : Shat → Type) (_ : ∀ s, NormedAddCommGroup (V s))
            (_ : ∀ s, InnerProductSpace ℝ (V s))
            (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))) V))
            (_ : FiberBundle (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))) V)
            (e : TotalSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))) V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮
              𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))), I⟯ M)
            (ℓ : ℝ), 0 < ℓ ∧ range (fun s : Shat => e ⟨s, 0⟩) = S ∧
            ∀ x, infDist x S ≤ ℓ → ‖(e.symm x).2‖ = infDist x S) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨S, hSne, hSc, -, -, hslice, hrel, -, -, hout, ε, hε, ψ, hψs, hψ, hψexp, -, hdS, -, -⟩ :=
    exists_finite_soul_strict_outward_tube_data g hr hnorm hsec
  refine ⟨S, hSne, hSc, hrel, fun h2 => ?_⟩
  rw [h2] at hslice
  obtain ⟨Shat, hShat, hrest⟩ := soulBase_surface_carrier g hr2 hnorm hdim hSc hSne hslice
  refine ⟨Shat, hShat, ?_⟩
  intro _
  obtain ⟨hc, ht, hm, b, hb, hbinj, hbS, R, hRb, hR⟩ := hrest
  have instC : CompactSpace Shat := hc
  have instT : T2Space Shat := ht
  have instM : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ Shat := hm
  obtain ⟨V, i1, i2, i3, i4, i5, i6, i7, ιE, hι, hιb, hιlin, hιnorm, hιν, hιonto, -⟩ :=
    exists_soulNormalBundle (EB := Fin 2 → ℝ) g hr2 hslice b hb hbS ⟨R, hRb, hR⟩
  obtain ⟨φ, ℓ, hℓ, e, hrange, hradius, -⟩ := exists_finite_normalFlowMap_tube_radius g hr hnorm
    hsec hSc hSne hout hε ψ hψs hψ hψexp hdS b hbinj hbS ⟨R, hRb, hR⟩ ιE hι hιb hιlin hιnorm hιν
    hιonto p
  exact ⟨V, i1, i2, i3, i4, e, ℓ, hℓ, hrange, hradius⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end
