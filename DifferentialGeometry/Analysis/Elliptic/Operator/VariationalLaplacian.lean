module

public import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothH1Density
public import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem resolvent_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (Operator.resolvent (I := I) (M := M) g) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h_orth : ∀ v : Regularity.H1Compl g,
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v, f⟫_ℝ = 0 := by
    intro v
    have h := resolvent_inner_eq_lpFunctional (I := I) (M := M) g f v
    rw [hf] at h
    rw [inner_zero_left] at h
    linarith
  have h_dense : DenseRange (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g) :=
    denseRange (I := I) (M := M) g
  have h_inner_zero : ∀ w : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
      (innerSL ℝ f) w = 0 := by
    intro w
    have h_eq_on_range :
        (fun y : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) =>
            (innerSL ℝ f) y) ∘ (Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g) =
        (fun _ : Regularity.H1Compl g => (0 : ℝ)) := by
      funext v
      change ⟪f, Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g v⟫_ℝ = 0
      rw [real_inner_comm]
      exact h_orth v
    have h_func_eq :
        (fun y : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) =>
            (innerSL ℝ f) y) =
        (fun _ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => (0 : ℝ)) :=
      h_dense.equalizer (innerSL ℝ f).continuous continuous_const h_eq_on_range
    have := congrFun h_func_eq w
    exact this
  have h_self : ⟪f, f⟫_ℝ = 0 := by
    have := h_inner_zero f
    rwa [innerSL_apply_apply] at this
  rw [real_inner_self_eq_norm_sq] at h_self
  have h_norm_zero : ‖f‖ = 0 := by
    have h_pow_zero : ‖f‖ ^ 2 = 0 := h_self
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h_pow_zero
  exact norm_eq_zero.mp h_norm_zero

def laplacianDomain (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (Regularity.H1Compl g) :=
  LinearMap.range (Operator.resolvent (I := I) (M := M) g).toLinearMap

lemma laplacianDomain_mem_iff (g : SmoothRiemannianMetric I M) {u : Regularity.H1Compl g} :
    u ∈ laplacianDomain (I := I) (M := M) g ↔
      ∃ f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
        u = Operator.resolvent (I := I) (M := M) g f := by
  unfold laplacianDomain
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩
  · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩

def laplacianDomain.preimage (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  Classical.choose ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)

@[simp] lemma resolvent_laplacianDomain_preimage_eq
    (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    Operator.resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g u) =
      (u : Regularity.H1Compl g) :=
  (Classical.choose_spec ((laplacianDomain_mem_iff (I := I) (M := M) g).mp u.2)).symm

lemma laplacianDomain_preimage_zero (g : SmoothRiemannianMetric I M) :
    laplacianDomain.preimage (I := I) (M := M) g
        (0 : laplacianDomain (I := I) (M := M) g) = 0 := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(Operator.resolvent (I := I) (M := M) g).map_zero]
  rfl

lemma laplacianDomain_preimage_add (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (u + v) =
      laplacianDomain.preimage (I := I) (M := M) g u +
      laplacianDomain.preimage (I := I) (M := M) g v := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(Operator.resolvent (I := I) (M := M) g).map_add]
  rw [resolvent_laplacianDomain_preimage_eq, resolvent_laplacianDomain_preimage_eq]
  rfl

lemma laplacianDomain_preimage_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (u : laplacianDomain (I := I) (M := M) g) :
    laplacianDomain.preimage (I := I) (M := M) g (c • u) =
      c • laplacianDomain.preimage (I := I) (M := M) g u := by
  apply resolvent_injective (I := I) (M := M) g
  rw [resolvent_laplacianDomain_preimage_eq]
  rw [(Operator.resolvent (I := I) (M := M) g).map_smul]
  rw [resolvent_laplacianDomain_preimage_eq]
  rfl

def laplacianDomain.preimageLin (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun := laplacianDomain.preimage (I := I) (M := M) g
  map_add' := laplacianDomain_preimage_add (I := I) (M := M) g
  map_smul' c u := laplacianDomain_preimage_smul (I := I) (M := M) g c u

def laplacianOp (g : SmoothRiemannianMetric I M) :
    laplacianDomain (I := I) (M := M) g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ((Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g).toLinearMap.comp
    (laplacianDomain (I := I) (M := M) g).subtype) -
  laplacianDomain.preimageLin (I := I) (M := M) g

@[simp] lemma laplacianOp_apply (g : SmoothRiemannianMetric I M)
    (u : laplacianDomain (I := I) (M := M) g) :
    laplacianOp (I := I) (M := M) g u =
      Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u : Regularity.H1Compl g) -
        laplacianDomain.preimage (I := I) (M := M) g u := by
  unfold laplacianOp
  rw [LinearMap.sub_apply]
  rfl

theorem laplacianOp_resolvent (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    laplacianOp (I := I) (M := M) g
        ⟨Operator.resolvent (I := I) (M := M) g f,
          (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ =
      Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (Operator.resolvent (I := I) (M := M) g f) - f := by
  rw [laplacianOp_apply]
  have h_preimage_eq :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨Operator.resolvent (I := I) (M := M) g f,
            (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨f, rfl⟩⟩ = f := by
    apply resolvent_injective (I := I) (M := M) g
    rw [resolvent_laplacianDomain_preimage_eq]
  rw [h_preimage_eq]

lemma smoothToH1Compl_mem_laplacianDomain
    {g : SmoothRiemannianMetric I M} (u : Regularity.SmoothScalar g) :
    Regularity.smoothToH1Compl (I := I) (M := M) g u ∈
      laplacianDomain (I := I) (M := M) g := by
  rw [laplacianDomain_mem_iff]
  refine ⟨Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical, ?_⟩
  exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u

theorem laplacianOp_smoothToH1Compl
    {g : SmoothRiemannianMetric I M} (u : Regularity.SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨Regularity.smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u -
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical := by
  rw [show (⟨Regularity.smoothToH1Compl (I := I) (M := M) g u,
        smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ :
        laplacianDomain (I := I) (M := M) g) =
      ⟨Operator.resolvent (I := I) (M := M) g
        (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical),
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical, rfl⟩⟩ from ?_]
  · rw [laplacianOp_resolvent]
    have h_eq : Operator.resolvent (I := I) (M := M) g
          (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.oneSubLapClassical) =
        Regularity.smoothToH1Compl (I := I) (M := M) g u :=
      (smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u).symm
    rw [h_eq, Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl]
  · apply Subtype.ext
    exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) u

theorem laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian
    {g : SmoothRiemannianMetric I M} (u : Regularity.SmoothScalar g) :
    laplacianOp (I := I) (M := M) g
        ⟨Regularity.smoothToH1Compl (I := I) (M := M) g u,
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) u⟩ =
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g u.laplacian := by
  rw [laplacianOp_smoothToH1Compl]
  rw [← map_sub, Regularity.SmoothScalar.sub_oneSubLapClassical]

private lemma h1Inner_eq_lpInner_with_preimage
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪(u : Regularity.H1Compl g), (v : Regularity.H1Compl g)⟫_ℝ =
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (v : Regularity.H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ := by
  have h_u_eq : (u : Regularity.H1Compl g) = Operator.resolvent (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g u) :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g u).symm
  rw [h_u_eq]
  exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g
    (laplacianDomain.preimage (I := I) (M := M) g u) (v : Regularity.H1Compl g)

private lemma lpInner_preimage_swap
    (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (v : Regularity.H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g u⟫_ℝ =
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u : Regularity.H1Compl g),
        laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ := by
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g u v]
  rw [← h1Inner_eq_lpInner_with_preimage (I := I) (M := M) g v u]
  exact real_inner_comm _ _

theorem laplacianOp_symmetric (g : SmoothRiemannianMetric I M)
    (u v : laplacianDomain (I := I) (M := M) g) :
    ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u : Regularity.H1Compl g),
        laplacianOp (I := I) (M := M) g v⟫_ℝ =
      ⟪laplacianOp (I := I) (M := M) g u,
        Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (v : Regularity.H1Compl g)⟫_ℝ := by
  rw [laplacianOp_apply, laplacianOp_apply]
  rw [inner_sub_right, inner_sub_left]
  have h_swap := lpInner_preimage_swap (I := I) (M := M) g v u
  have h_swap_inner :
      ⟪Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (u : Regularity.H1Compl g),
          laplacianDomain.preimage (I := I) (M := M) g v⟫_ℝ =
        ⟪laplacianDomain.preimage (I := I) (M := M) g u,
          Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (v : Regularity.H1Compl g)⟫_ℝ := by
    rw [h_swap, real_inner_comm]
  linarith [h_swap_inner]

end Elliptic.Operator
end Analysis
end DifferentialGeometry

end

section GreenIdentityBody

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_h1Compl_smoothToH1Compl_eq_integral
    (g : SmoothRiemannianMetric I M) (u : Regularity.H1Compl g) (ψ : Regularity.SmoothScalar g) :
    ⟪u, Regularity.smoothToH1Compl (I := I) (M := M) g ψ⟫_ℝ =
      (∫ x, ((H1ComplToLp (I := I) (M := M) g u :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ψ.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, ((Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g
            ⟨ψ.toFun, ψ.smooth⟩ u :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let ψH := Regularity.smoothToH1Compl (I := I) (M := M) g ψ
  let ψLp := smoothToLp (I := I) (M := M) g ψ
  let oneLp : Lp ℝ 2 μ :=
    (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ : M => (1 : ℝ))
  let L : Regularity.H1Compl g → ℝ := fun u => ⟪u, ψH⟫_ℝ
  let R : Regularity.H1Compl g → ℝ := fun u =>
    ⟪H1ComplToLp (I := I) (M := M) g u, ψLp⟫_ℝ +
      ⟪Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ
  have hL_cont : Continuous L := by
    dsimp only [L]
    exact continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hR_cont : Continuous R := by
    dsimp only [R]
    have h1 : Continuous (fun u : Regularity.H1Compl g =>
        ⟪H1ComplToLp (I := I) (M := M) g u, ψLp⟫_ℝ) :=
      continuous_inner.comp
        ((H1ComplToLp (I := I) (M := M) g).continuous.prodMk continuous_const)
    have h2 : Continuous (fun u : Regularity.H1Compl g =>
        ⟪Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ) :=
      continuous_inner.comp
        ((Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩).continuous.prodMk
          continuous_const)
    exact h1.add h2
  have h_smooth : ∀ v : Regularity.SmoothScalar g, L (Regularity.smoothToH1Compl (I := I) (M := M) g v) =
      R (Regularity.smoothToH1Compl (I := I) (M := M) g v) := by
    intro v
    dsimp only [L, R, ψH, ψLp]
    rw [Operator.inner_smoothToH1Compl_smoothToH1Compl (I := I) (M := M) (g := g) v ψ]
    rw [Regularity.smoothScalarH1Inner_def (I := I) (M := M) (g := g) (f := v) (h := ψ)]
    have hUv : H1ComplToLp (I := I) (M := M) g
        (Regularity.smoothToH1Compl (I := I) (M := M) g v) =
        smoothToLp (I := I) (M := M) g v :=
      H1ComplToLp_smoothToH1Compl (I := I) (M := M) g v
    rw [hUv]
    have hfirst : ⟪smoothToLp (I := I) (M := M) g v,
        smoothToLp (I := I) (M := M) g ψ⟫_ℝ =
        ∫ x, v.toFun x * ψ.toFun x ∂μ := by
      rw [L2.inner_def]
      simp only [smoothToLp_apply]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp v.memLp_two, MemLp.coeFn_toLp ψ.memLp_two]
        with x hv hψ
      rw [hv, hψ, Real.inner_apply]
    rw [hfirst]
    have hgrad : Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩
        (Regularity.smoothToH1Compl (I := I) (M := M) g v) =
        Regularity.GradInner.CLM.gradInnerSmooth (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ v :=
      Regularity.GradInner.CLM.gradInnerCLM_smoothToH1Compl (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ v
    rw [hgrad]
    have hsecond : ⟪Regularity.GradInner.CLM.gradInnerSmooth (I := I) (M := M) g
          ⟨ψ.toFun, ψ.smooth⟩ v, oneLp⟫_ℝ =
        ∫ x, (Regularity.GradInner.CLM.gradInnerSmooth (I := I) (M := M) g
          ⟨ψ.toFun, ψ.smooth⟩ v : M → ℝ) x ∂μ := by
      dsimp only [oneLp]
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (MeasureTheory.memLp_const (1 : ℝ) :
          MemLp (fun _ : M => (1 : ℝ)) 2 μ)] with x hx
      rw [hx, Real.inner_apply, mul_one]
    rw [hsecond]
    congr 1
    apply integral_congr_ae
    filter_upwards [Regularity.GradInner.CLM.gradInnerSmooth_coeFn (I := I) (M := M) g
      ⟨ψ.toFun, ψ.smooth⟩ v] with x hx
    rw [hx]
    rw [grad_g_apply (I := I) (M := M) (g := g)
      (f := (⟨v.toFun, v.smooth⟩ : C^∞⟮I, M; ℝ⟯)) x,
      grad_g_apply (I := I) (M := M) (g := g)
      (f := (⟨ψ.toFun, ψ.smooth⟩ : C^∞⟮I, M; ℝ⟯)) x]
    simp only [ContMDiffMap.coeFn_mk]
    exact g.symm x _ _
  have h_all : L = R := (Operator.denseRange_smoothToH1Compl (I := I) (M := M) g).equalizer
    hL_cont hR_cont (funext h_smooth)
  have h := congrFun h_all u
  dsimp only [L, R, ψH, ψLp] at h
  rw [h]
  have hU : ⟪H1ComplToLp (I := I) (M := M) g u,
      smoothToLp (I := I) (M := M) g ψ⟫_ℝ =
      ∫ x, ((H1ComplToLp (I := I) (M := M) g u : Lp ℝ 2 μ) : M → ℝ) x *
        ψ.toFun x ∂μ := by
    rw [L2.inner_def]
    simp only [smoothToLp_apply]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ψ.memLp_two] with x hψ
    rw [hψ, Real.inner_apply]
  rw [hU]
  have hG : ⟪Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ =
      ∫ x, ((Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u :
        Lp ℝ 2 μ) : M → ℝ) x ∂μ := by
    dsimp only [oneLp]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (MeasureTheory.memLp_const (1 : ℝ) :
        MemLp (fun _ : M => (1 : ℝ)) 2 μ)] with x hx
    rw [hx, Real.inner_apply, mul_one]
  rw [hG]


omit [NeZero (Module.finrank ℝ E)] in
theorem integral_inner_grad_eq_neg_integral_laplacian_mul
    (g : SmoothRiemannianMetric I M)
    {u : Regularity.H1Compl g} (hu : u ∈ Operator.laplacianDomain g)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    ∫ x, ((Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ, hψ⟩ u :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, ((Operator.laplacianOp (I := I) (M := M) g ⟨u, hu⟩ :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ψ x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let ψS : Regularity.SmoothScalar g := ⟨ψ, hψ⟩
  let ψH := Regularity.smoothToH1Compl (I := I) (M := M) g ψS
  let ψLp := smoothToLp (I := I) (M := M) g ψS
  let U : Lp ℝ 2 μ := H1ComplToLp (I := I) (M := M) g u
  let P : Lp ℝ 2 μ := Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u, hu⟩
  have hpair := inner_h1Compl_smoothToH1Compl_eq_integral (I := I) (M := M) g u ψS
  have hUint : (∫ x, (U : M → ℝ) x * ψ x ∂μ) = ⟪U, ψLp⟫_ℝ := by
    dsimp only [ψLp]
    rw [L2.inner_def]
    simp only [smoothToLp_apply]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ψS.memLp_two] with x hx
    rw [hx, Real.inner_apply]
  rw [hUint] at hpair
  have hres : ⟪u, ψH⟫_ℝ = ⟪ψLp, P⟫_ℝ := by
    have hu_eq : (u : Regularity.H1Compl g) = Operator.resolvent (I := I) (M := M) g P :=
      (Operator.resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨u, hu⟩).symm
    rw [hu_eq, Operator.resolvent_inner_eq_lpFunctional]
    rw [H1ComplToLp_smoothToH1Compl]
  have hG : (∫ x, ((Regularity.GradInner.CLM.gradInnerCLM (I := I) (M := M) g ⟨ψ, hψ⟩ u :
        Lp ℝ 2 μ) : M → ℝ) x ∂μ) = ⟪ψLp, P⟫_ℝ - ⟪U, ψLp⟫_ℝ := by
    linarith [hpair, hres]
  have htarget : (∫ x, ((Operator.laplacianOp (I := I) (M := M) g ⟨u, hu⟩ :
        Lp ℝ 2 μ) : M → ℝ) x * ψ x ∂μ) = ⟪U - P, ψLp⟫_ℝ := by
    have hlap : Operator.laplacianOp (I := I) (M := M) g ⟨u, hu⟩ = U - P := by
      rw [Operator.laplacianOp_apply]
    dsimp only [ψLp]
    rw [hlap, L2.inner_def]
    simp only [smoothToLp_apply]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ψS.memLp_two] with x hx
    rw [hx, Real.inner_apply]
  rw [htarget, inner_sub_left, real_inner_comm ψLp P]
  linarith [hG]

end DifferentialGeometry.Analysis.Elliptic

end

end GreenIdentityBody
