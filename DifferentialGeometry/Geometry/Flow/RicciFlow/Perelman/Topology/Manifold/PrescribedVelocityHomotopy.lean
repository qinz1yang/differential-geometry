import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Exponential.Defs
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian.Geodesic

theorem exists_homotopy_with_prescribed_initial_velocity
    (g : SmoothRiemannianMetric I M)
    {n : ℕ∞}
    {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent n
      (fun t => (⟨γ t, V t⟩ : TangentBundle I M)))
    (hVc : IsCompact (closure {t : ℝ | V t ≠ 0})) :
    ∃ F : ℝ × ℝ → M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n F ∧
      (∀ t, F (0, t) = γ t) ∧
      (∀ t, (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (s, t)) 0 (1 : ℝ) : E) = V t) ∧
      (∀ t, V t = 0 → ∀ s, F (s, t) = γ t) := by
  classical
  let initial : ℝ → TangentBundle I M := fun t =>
    (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
      (γ t) (V t) : TangentBundle I M)
  let K : Set (TangentBundle I M) := initial '' closure {t : ℝ | V t ≠ 0}
  have hK : IsCompact K := hVc.image hV.continuous
  obtain ⟨psi, hpsi, hpsic, hpsione⟩ :=
    exists_bump_nhds (I := I.tangent) hK
  let X : (q : TangentBundle I M) → TangentSpace I.tangent q :=
    fun q => psi q • geodesicVectorField (I := I) g q
  have hX : ContMDiff I.tangent I.tangent.tangent ∞
      (fun q : TangentBundle I M =>
        (⟨q, X q⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
    exact hpsi.smul_section (contMDiff_geodesicVectorField (I := I) g)
  have hXc : IsCompact (tsupport X) := by
    change HasCompactSupport (psi • geodesicVectorField (I := I) g)
    exact hpsic.smul_right
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let hcomplete : ∀ q : TangentBundle I M,
      ∃ c : ℝ → TangentBundle I M,
        c 0 = q ∧ IsMIntegralCurve c X :=
    exists_globalIntegralCurve_of_compactSupport
      (I := I.tangent) (M := TangentBundle I M) X hX hXc
  have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M =>
        curveAt X hcomplete p.2 p.1) :=
    contMDiff_globalFlow_joint_of_compactSupport
      (I := I.tangent) (M := TangentBundle I M) X hX hXc
  let f : ℝ × ℝ → M := fun p =>
    (curveAt X hcomplete (initial p.2) p.1).proj
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n f := by
    have hin : ContMDiff
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod I.tangent) n
        (fun p : ℝ × ℝ => (p.1, initial p.2)) :=
      contMDiff_fst.prodMk (hV.comp contMDiff_snd)
    have hlift : ContMDiff
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent n
        (fun p : ℝ × ℝ => curveAt X hcomplete (initial p.2) p.1) :=
      (hflow.of_le (WithTop.coe_le_coe.mpr (le_top : n ≤ ⊤))).comp hin
    have hproj : ContMDiff I.tangent I n
        (fun q : TangentBundle I M => q.proj) :=
      (contMDiff_proj (TangentSpace I)).of_le le_top
    change ContMDiff
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n
      (fun p : ℝ × ℝ =>
        (curveAt X hcomplete (initial p.2) p.1).proj)
    exact hproj.comp hlift
  have hfzero : ∀ t, f (0, t) = γ t := by
    intro t
    simp only [f, curveAt_zero]
    rfl
  have hstat (t : ℝ) (hVt : V t = 0) : ∀ s, f (s, t) = γ t := by
    have hinit : initial t =
        (⟨γ t, (0 : E)⟩ : TangentBundle I M) := by
      simp only [initial, hVt]
      rfl
    have hXt : X (initial t) = 0 := by
      rw [hinit]
      simp only [X, geodesicVectorField_zero_section]
      exact smul_zero _
    have hconst : IsMIntegralCurve (fun _ : ℝ => initial t) X := by
      intro s
      rw [hXt, ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const (c := initial t) (x := s)
        (I := 𝓘(ℝ, ℝ)) (I' := I.tangent)
    have hXone : ContMDiff I.tangent I.tangent.tangent 1
        (fun q : TangentBundle I M =>
          (⟨q, X q⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
      hX.of_le (by norm_num)
    have heq := integralCurve_eq_of_agree_zero X hXone
      (curveAt_integralCurve X hcomplete (initial t)) hconst (by
        rw [curveAt_zero])
    intro s
    have hc : curveAt X hcomplete (initial t) s = initial t :=
      congrFun heq s
    simp only [f, hc, initial]
  have hfield : ∀ t, (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, t)) 0 (1 : ℝ) : E) = V t := by
    intro t
    by_cases hVt : V t = 0
    · have hconst := hstat t hVt
      have heq : (fun s => f (s, t)) = fun _ : ℝ => γ t := funext hconst
      rw [heq, hVt, mfderiv_const]
      rfl
    · let c : ℝ → TangentBundle I M := fun u =>
        curveAt X hcomplete (initial t) u
      have hc : IsMIntegralCurve c X :=
        curveAt_integralCurve X hcomplete (initial t)
      have hinitK : initial t ∈ K :=
        ⟨t, subset_closure hVt, rfl⟩
      have hpsinit : psi =ᶠ[𝓝 (initial t)] 1 :=
        eventually_nhdsSet_iff_forall.mp hpsione (initial t) hinitK
      have hpsic : ∀ᶠ u in 𝓝 0, psi (c u) = 1 := by
        have hc0 : Tendsto c (𝓝 0) (𝓝 (initial t)) := by
          have hc0eq : c 0 = initial t := by
            simp only [c, curveAt_zero]
          rw [← hc0eq]
          exact (hc.continuous.continuousAt : ContinuousAt c 0)
        exact hpsinit.comp_tendsto hc0
      have hsrc0 : (c 0).proj ∈ (chartAt H (γ t)).source := by
        simp only [c, curveAt_zero]
        exact mem_chart_source H (γ t)
      have hcproj : Continuous (fun u => (c u).proj) :=
        ((contMDiff_proj (TangentSpace I) :
          ContMDiff I.tangent I ∞
            (fun q : TangentBundle I M => q.proj))).continuous.comp hc.continuous
      have hsrcc : ∀ᶠ u in 𝓝 0,
          (c u).proj ∈ (chartAt H (γ t)).source :=
        hcproj.continuousAt.eventually
          ((chartAt H (γ t)).open_source.mem_nhds hsrc0)
      have hchart : IsMIntegralCurveAt c
          (geodesicVectorFieldChart (I := I) g (γ t)) 0 := by
        rw [IsMIntegralCurveAt]
        filter_upwards [hc.isMIntegralCurveAt 0, hpsic, hsrcc] with u hu hpsiu hsrcu
        have hXu : X (c u) =
            geodesicVectorFieldChart (I := I) g (γ t) (c u) := by
          change psi (c u) • geodesicVectorField (I := I) g (c u) = _
          rw [hpsiu, one_smul]
          exact (geodesicVectorFieldChart_eq_geodesicVectorField
            (I := I) g (γ t) hsrcu).symm
        rw [hXu] at hu
        exact hu
      have hvel := hchart.mfderiv_proj_one hsrc0
      have hc0 : c 0 = initial t := by
        simp only [c, curveAt_zero]
      change (mfderiv 𝓘(ℝ, ℝ) I
        (fun s => (curveAt X hcomplete (initial t) s).proj) 0 (1 : ℝ) : E) = (initial t).snd
      conv_rhs => rw [← hc0]
      simpa only [c] using hvel
  refine ⟨f, hf, hfzero, hfield, ?_⟩
  intro t hVt s
  exact hstat t hVt s

end DifferentialGeometry.Topology.Manifold
