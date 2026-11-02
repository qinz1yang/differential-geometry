import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothBridge
import DifferentialGeometry.Analysis.Elliptic.Operator.VariationalLaplacian
import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.Defs

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_h1Compl_smoothToH1Compl_eq_integral
    (g : SmoothRiemannianMetric I M) (u : H1Compl g) (ψ : SmoothScalar g) :
    ⟪u, smoothToH1Compl (I := I) (M := M) g ψ⟫_ℝ =
      (∫ x, ((H1ComplToLp (I := I) (M := M) g u :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ψ.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, ((gradInnerCLM (I := I) (M := M) g
            ⟨ψ.toFun, ψ.smooth⟩ u :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let ψH := smoothToH1Compl (I := I) (M := M) g ψ
  let ψLp := smoothToLp (I := I) (M := M) g ψ
  let oneLp : Lp ℝ 2 μ :=
    (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ : M => (1 : ℝ))
  let L : H1Compl g → ℝ := fun u => ⟪u, ψH⟫_ℝ
  let R : H1Compl g → ℝ := fun u =>
    ⟪H1ComplToLp (I := I) (M := M) g u, ψLp⟫_ℝ +
      ⟪gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ
  have hL_cont : Continuous L := by
    dsimp only [L]
    exact continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hR_cont : Continuous R := by
    dsimp only [R]
    have h1 : Continuous (fun u : H1Compl g =>
        ⟪H1ComplToLp (I := I) (M := M) g u, ψLp⟫_ℝ) :=
      continuous_inner.comp
        ((H1ComplToLp (I := I) (M := M) g).continuous.prodMk continuous_const)
    have h2 : Continuous (fun u : H1Compl g =>
        ⟪gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ) :=
      continuous_inner.comp
        ((gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩).continuous.prodMk
          continuous_const)
    exact h1.add h2
  have h_smooth : ∀ v : SmoothScalar g, L (smoothToH1Compl (I := I) (M := M) g v) =
      R (smoothToH1Compl (I := I) (M := M) g v) := by
    intro v
    dsimp only [L, R, ψH, ψLp]
    rw [inner_smoothToH1Compl_smoothToH1Compl (I := I) (M := M) (g := g) v ψ]
    rw [smoothScalarH1Inner_def (I := I) (M := M) (g := g) (f := v) (h := ψ)]
    have hUv : H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g v) =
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
    have hgrad : gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩
        (smoothToH1Compl (I := I) (M := M) g v) =
        gradInnerSmooth (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ v :=
      gradInnerCLM_smoothToH1Compl (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ v
    rw [hgrad]
    have hsecond : ⟪gradInnerSmooth (I := I) (M := M) g
          ⟨ψ.toFun, ψ.smooth⟩ v, oneLp⟫_ℝ =
        ∫ x, (gradInnerSmooth (I := I) (M := M) g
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
    filter_upwards [gradInnerSmooth_coeFn (I := I) (M := M) g
      ⟨ψ.toFun, ψ.smooth⟩ v] with x hx
    rw [hx]
    rw [grad_g_apply (I := I) (M := M) (g := g)
      (f := (⟨v.toFun, v.smooth⟩ : C^∞⟮I, M; ℝ⟯)) x,
      grad_g_apply (I := I) (M := M) (g := g)
      (f := (⟨ψ.toFun, ψ.smooth⟩ : C^∞⟮I, M; ℝ⟯)) x]
    simp only [ContMDiffMap.coeFn_mk]
    exact g.symm x _ _
  have h_all : L = R := (denseRange_smoothToH1Compl (I := I) (M := M) g).equalizer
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
  have hG : ⟪gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u, oneLp⟫_ℝ =
      ∫ x, ((gradInnerCLM (I := I) (M := M) g ⟨ψ.toFun, ψ.smooth⟩ u :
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
    {u : H1Compl g} (hu : u ∈ laplacianDomain g)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (_hψ_cs : HasCompactSupport ψ) :
    ∫ x, ((gradInnerCLM (I := I) (M := M) g ⟨ψ, hψ⟩ u :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, ((laplacianOp (I := I) (M := M) g ⟨u, hu⟩ :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ψ x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let ψS : SmoothScalar g := ⟨ψ, hψ⟩
  let ψH := smoothToH1Compl (I := I) (M := M) g ψS
  let ψLp := smoothToLp (I := I) (M := M) g ψS
  let U : Lp ℝ 2 μ := H1ComplToLp (I := I) (M := M) g u
  let P : Lp ℝ 2 μ := laplacianDomain.preimage (I := I) (M := M) g ⟨u, hu⟩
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
    have hu_eq : (u : H1Compl g) = Laplacian.resolvent (I := I) (M := M) g P :=
      (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨u, hu⟩).symm
    rw [hu_eq, resolvent_inner_eq_lpFunctional]
    rw [H1ComplToLp_smoothToH1Compl]
  have hG : (∫ x, ((gradInnerCLM (I := I) (M := M) g ⟨ψ, hψ⟩ u :
        Lp ℝ 2 μ) : M → ℝ) x ∂μ) = ⟪ψLp, P⟫_ℝ - ⟪U, ψLp⟫_ℝ := by
    linarith [hpair, hres]
  have htarget : (∫ x, ((laplacianOp (I := I) (M := M) g ⟨u, hu⟩ :
        Lp ℝ 2 μ) : M → ℝ) x * ψ x ∂μ) = ⟪U - P, ψLp⟫_ℝ := by
    have hlap : laplacianOp (I := I) (M := M) g ⟨u, hu⟩ = U - P := by
      rw [laplacianOp_apply]
    dsimp only [ψLp]
    rw [hlap, L2.inner_def]
    simp only [smoothToLp_apply]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ψS.memLp_two] with x hx
    rw [hx, Real.inner_apply]
  rw [htarget, inner_sub_left, real_inner_comm ψLp P]
  linarith [hG]

end DifferentialGeometry.Analysis.Elliptic
