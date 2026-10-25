import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ExponentialMap
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import DifferentialGeometry.Analysis.Calculus.Inverse.SliceInjectivity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Bundle Filter Set _root_.Topology
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lRegularizedCurve_endpoint_injOn_closedBall_of_small_time
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    (R : Real) (hT : T ∈ D.regular) :
    ∃ eps : Real, 0 < eps ∧ ∀ b : Real, 0 < b → b < eps →
      Set.InjOn (fun W : TangentSpace I x ↦ lRegularizedCurve S T x W b)
        (Metric.closedBall 0 R) := by
  let F : E × Real → M := fun p ↦ lRegularizedCurve S T x p.1 p.2
  let U : Set (E × Real) :=
    lRegularizedJointDom S T x ∩ F ⁻¹' (chartAt H x).source
  let Phi : E × Real → E := fun p ↦
    (1 / 2 : Real) • ((extChartAt I x) (F p) - (extChartAt I x) x)
  let K : Set E := Metric.closedBall 0 R
  have hFall : ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ F
      (lRegularizedJointDom S T x) := lRegularizedCurve_smoothOn S hS T x
  have hU : IsOpen U := hFall.continuousOn.isOpen_inter_preimage
    (lRegularizedJointDom_open S hS T x) (chartAt H x).open_source
  have hKcpt : IsCompact K := isCompact_closedBall 0 R
  have hKconv : Convex Real K := convex_closedBall 0 R
  have hK0 : K ×ˢ ({0} : Set Real) ⊆ U := by
    rintro ⟨W, _⟩ ⟨hW, rfl⟩
    refine ⟨zero_mem_lRegularizedDomain S hS T x W hT, ?_⟩
    change F (W, 0) ∈ (chartAt H x).source
    rw [show F (W, 0) = x by
      change lRegularizedCurve S T x W 0 = x
      exact lRegularizedCurve_zero S T x W]
    exact mem_chart_source H x
  have hK0compact : IsCompact (K ×ˢ ({0} : Set Real)) :=
    hKcpt.prod isCompact_singleton
  obtain ⟨d, hd, hdU⟩ := hK0compact.exists_thickening_subset_open hU hK0
  let r : Real := d / 3
  let V : Set E := Metric.thickening r K
  let St : Set Real := Set.Ioo (-r) r
  have hr : 0 < r := div_pos hd (by norm_num)
  have hV : IsOpen V := Metric.isOpen_thickening
  have hKV : K ⊆ V := Metric.self_subset_thickening hr K
  have hSt : IsOpen St := isOpen_Ioo
  have h0St : (0 : Real) ∈ St := by exact ⟨by linarith, by linarith⟩
  have hVSU : V ×ˢ St ⊆ U := by
    rintro ⟨W, s⟩ ⟨hW, hs⟩
    apply hdU
    rw [Metric.mem_thickening_iff]
    rw [Metric.mem_thickening_iff] at hW
    obtain ⟨Z, hZ, hWZ⟩ := hW
    refine ⟨(Z, (0 : Real)), ⟨hZ, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    have hsabs : |s| < r := by
      by_cases hs0 : 0 ≤ s
      · simpa only [abs_of_nonneg hs0] using hs.2
      · rw [abs_of_neg (lt_of_not_ge hs0)]
        linarith [hs.1]
    have hmax : max (dist W Z) |s| < r := max_lt hWZ hsabs
    exact hmax.trans (by dsimp only [r]; linarith)
  have hPhiM : ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real))
      𝓘(Real, E) 2 Phi U := by
    have hchart : ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real))
        𝓘(Real, E) 2 (fun p ↦ (extChartAt I x) (F p)) U :=
      (contMDiffOn_extChartAt (I := I) (n := 2) (x := x)).comp
        ((hFall.of_le (by decide :
          (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).mono inter_subset_left)
          inter_subset_right
    have hc : ContMDiffOn (modelWithCornersSelf Real E |>.prod
        (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real Real) 2
          (fun _ : E × Real ↦ (1 / 2 : Real)) U :=
      contMDiffOn_const
    have hdifference : ContMDiffOn (modelWithCornersSelf Real E |>.prod
        (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real E) 2
          (fun p ↦ (extChartAt I x) (F p) - (extChartAt I x) x) U :=
      hchart.sub contMDiffOn_const
    have hsmul := hc.smul hdifference
    have hfun :
        (fun _ : E × Real ↦ (1 / 2 : Real)) •
            (fun p ↦ (extChartAt I x) (F p) - (extChartAt I x) x) =
          (fun p ↦ (1 / 2 : Real) •
            ((extChartAt I x) (F p) - (extChartAt I x) x)) := by
      funext p
      rfl
    rw [hfun] at hsmul
    exact hsmul
  have hPhi : ContDiffOn Real 2 Phi (V ×ˢ St) := by
    have hPhiU : ContDiffOn Real 2 Phi U := by
      rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
        ← chartedSpaceSelf_prod]
      exact hPhiM
    exact hPhiU.mono hVSU
  have hzero : ∀ W ∈ V, Phi (W, 0) = 0 := by
    intro W _
    change (1 / 2 : Real) •
      ((extChartAt I x) (F (W, 0)) - (extChartAt I x) x) = 0
    rw [show F (W, 0) = x by
      change lRegularizedCurve S T x W 0 = x
      exact lRegularizedCurve_zero S T x W]
    simp only [sub_self, smul_zero]
  have hlaunch : ∀ W ∈ V,
      (fderiv Real Phi (W, 0)) ((0 : E), (1 : Real)) = W := by
    intro W hW
    have hp : (W, (0 : Real)) ∈ V ×ˢ St := ⟨hW, h0St⟩
    have hPhiDiff : DifferentiableAt Real Phi (W, 0) :=
      ((hPhi.differentiableOn (by norm_num)) (W, 0) hp).differentiableAt
        ((hV.prod hSt).mem_nhds hp)
    have htime := hPhiDiff.hasFDerivAt.comp (0 : Real)
      (hasFDerivAt_prodMk_right W 0)
    have hchartvel :
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real ↦ F (W, s)) 0) (1 : Real) = (2 : Real) • W := by
      have hfun : (fun s : Real ↦ F (W, s)) = lRegularizedCurve S T x W := by
        funext s
        rfl
      rw [hfun]
      exact lRegularizedCurve_velocity_zero S hS T x W hT
    have hcurveM : ContMDiffAt (modelWithCornersSelf Real Real) I 1
        (fun s : Real ↦ F (W, s)) 0 := by
      have hcomp : ContMDiffAt (modelWithCornersSelf Real Real) I ∞
          ((fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2) ∘ Prod.mk W) 0 :=
        (lRegularizedCurve_smoothAt S hS T x W hT).comp (0 : Real)
          (contMDiff_const.prodMk contMDiff_id).contMDiffAt
      have hfun :
          (fun p : E × Real ↦ lRegularizedCurve S T x p.1 p.2) ∘ Prod.mk W =
            (fun s : Real ↦ F (W, s)) := by
        funext s
        rfl
      rw [hfun] at hcomp
      exact hcomp.of_le (by norm_num)
    have hcurveD : HasMFDerivAt (modelWithCornersSelf Real Real) I
        (fun s : Real ↦ F (W, s)) 0
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real ↦ F (W, s)) 0) :=
      (hcurveM.mdifferentiableAt (by norm_num)).hasMFDerivAt
    have hextD : HasMFDerivAt I (modelWithCornersSelf Real E)
        (extChartAt I x) x (ContinuousLinearMap.id Real E) := by
      have hm := ((contMDiffAt_extChartAt (I := I) (n := 1) (x := x)).mdifferentiableAt
        (by norm_num)).hasMFDerivAt
      rw [mfderiv_extChartAt_self (I := I) (x := x)] at hm
      exact hm
    have hcurve0 : F (W, 0) = x := by
      change lRegularizedCurve S T x W 0 = x
      exact lRegularizedCurve_zero S T x W
    have hextD' : HasMFDerivAt I (modelWithCornersSelf Real E)
        (extChartAt I x) (F (W, 0)) (ContinuousLinearMap.id Real E) := by
      rw [hcurve0]
      exact hextD
    have hchart : HasFDerivAt (fun s : Real ↦ (extChartAt I x) (F (W, s)))
        (tangentLinearMapToModel
          (mfderiv (modelWithCornersSelf Real Real) I
            (fun s : Real ↦ F (W, s)) 0)) 0 := by
      have hm := hextD'.comp 0 hcurveD
      have hf := hasMFDerivAt_iff_hasFDerivAt.mp hm
      have hfun : (extChartAt I x) ∘ (fun s : Real ↦ F (W, s)) =
          (fun s : Real ↦ (extChartAt I x) (F (W, s))) := by
        rfl
      rw [hfun] at hf
      apply hf.congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      with_unfolding_all rfl
    have htime' : HasFDerivAt (fun s : Real ↦ Phi (W, s))
        ((1 / 2 : Real) •
          tangentLinearMapToModel
            (mfderiv (modelWithCornersSelf Real Real) I
              (fun s : Real ↦ F (W, s)) 0)) 0 := by
      exact (hchart.sub_const _).const_smul (1 / 2 : Real)
    have heq := htime.unique htime'
    have heq1 := congrArg (fun L : Real →L[Real] E ↦ L 1) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at heq1
    change (fderiv Real Phi (W, 0)) ((0 : E), (1 : Real)) =
      (1 / 2 : Real) •
        tangentLinearMapToModel
          (mfderiv (modelWithCornersSelf Real Real) I
            (fun s : Real ↦ F (W, s)) 0) 1 at heq1
    let v0 : E :=
      tangentLinearMapToModel
        (mfderiv (modelWithCornersSelf Real Real) I
          (fun s : Real ↦ F (W, s)) 0) 1
    have hv0 : v0 = (2 : Real) • W := by
      have hmodel := congrArg (tangentSpaceModelContinuousLinearEquiv
        (I := I) (F (W, 0))) hchartvel
      rw [hcurve0] at hmodel
      dsimp only [v0]
      convert hmodel using 1 <;> with_unfolding_all rfl
    have heq1' : (fderiv Real Phi (W, 0)) ((0 : E), (1 : Real)) =
        (1 / 2 : Real) • v0 := by
      exact heq1
    rw [hv0, smul_smul] at heq1'
    norm_num at heq1'
    exact heq1'
  obtain ⟨eps, heps, hinj⟩ :=
    DifferentialGeometry.Analysis.exists_injOn_slice_of_fderiv_snd_eq_id
      (Φ := Phi) (K := K) (V := V) (S := St) hKcpt hKconv hV hKV hSt h0St hPhi hzero hlaunch
  refine ⟨eps, heps, ?_⟩
  intro b hb hb_eps W hW Z hZ hEq
  apply hinj b hb hb_eps hW hZ
  exact congrArg (fun y : M ↦
    (1 / 2 : Real) • ((extChartAt I x) y - (extChartAt I x) x)) hEq

end DifferentialGeometry.RicciFlow.Perelman
