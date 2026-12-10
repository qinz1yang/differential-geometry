module

public import DifferentialGeometry.Geometry.Connection.SourceCovariantPartial
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.Pullback
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackCross

public section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem covDerivAlong_comp_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : A → M} {s : Set A}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ U s)
    {c v : ℝ → A} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hv : DifferentiableAt ℝ v t) (hz : c t ∈ s) :
    covDerivAlong g (U ∘ c)
        (fun r => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (c r) (v r)) t =
      sourceCovariantPartial g U (c t) (deriv c t) (v t) +
        mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (c t) (deriv v t) := by
  let F := (extChartAt 𝓘(ℝ, E) (U (c t))) ∘ U
  have hUz := (hU (c t) hz).contMDiffAt (hs.mem_nhds hz)
  have hF : ContDiffAt ℝ 2 F (c t) :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := U (c t))).comp (c t) hUz).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hrepnear : (fun q =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U (c t))).continuousLinearMapAt ℝ (U q) ∘L
        mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U q) =ᶠ[𝓝 (c t)] fderiv ℝ F := by
    filter_upwards [hs.mem_nhds hz, hUz.continuousAt
      ((chartAt E (U (c t))).open_source.mem_nhds (mem_chart_source E (U (c t))))] with q hq hchart
    exact chartCoord_source_mfderiv
      (((hU q hq).contMDiffAt (hs.mem_nhds hq)).mdifferentiableAt (by simp)) (U (c t)) hchart
  have hrep : chartRepAt (U ∘ c) (fun r => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (c r) (v r)) t =ᶠ[𝓝 t]
      (fun r => fderiv ℝ F (c r) (v r)) := by
    filter_upwards [hc.continuousAt.eventually hrepnear] with r hr
    exact congrArg (fun L => L (v r)) hr
  have hd := (hDF.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).clm_apply hv.hasDerivAt
  have hdrep := hd.congr_of_eventuallyEq hrep
  have hcurve := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hcov := Derivative.covDerivAlong_chartCoord g (U ∘ c)
    (fun r => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (c r) (v r)) t
  have hself (X : TangentSpace 𝓘(ℝ, E) (U (c t))) :
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U (c t))).continuousLinearMapAt ℝ (U (c t)) X = X :=
    (trivToE_basepoint (U (c t)) X).trans
      (tangentSpaceModelContinuousLinearEquiv_apply (U (c t)) X)
  erw [hself] at hcov
  have hsecond := sourceCovariantPartial_chart g hs hU hz (deriv c t) (v t)
  rw [hself] at hsecond
  have hpartial : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (c t) (deriv v t) = fderiv ℝ F (c t) (deriv v t) := by
    have hp := congrArg (fun L => L (deriv v t)) hrepnear.eq_of_nhds
    erw [hself] at hp
    exact hp
  have hsecondD : fderiv ℝ (fun q => fderiv ℝ F q (v t)) (c t) (deriv c t) =
      fderiv ℝ (fderiv ℝ F) (c t) (deriv c t) (v t) := by
    rw [fderiv_clm_apply hDF (differentiableAt_const (v t))]
    simp
  rw [hcov, hsecond, hpartial]
  rw [chartCovDerivAlong_def, hdrep.deriv, hrep.eq_of_nhds]
  change _ + _ = (fderiv ℝ (fun q => fderiv ℝ F q (v t)) (c t) (deriv c t) + _) + _
  rw [hsecondD]
  have hchart : deriv (AlongCurve.chartCurve (I := 𝓘(ℝ, E)) (U (c t)) (U ∘ c)) t =
      fderiv ℝ F (c t) (deriv c t) := hcurve.deriv
  erw [hchart]
  exact add_right_comm _ _ _

theorem covDerivAlong_pullbackMetricCross_symm {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ N)
    (γ : ℝ → Q) (V : ∀ s, TangentSpace I (γ s)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    covDerivAlong (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (fun s => Φ (γ s))
        (fun s => mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (γ s) (V s)) t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (γ t) (covDerivAlong g γ V t) := by
  have hsymm_comp (y : Q) (X : TangentSpace I y) :
      mfderiv 𝓘(ℝ, E) I (Φ.symm : N → Q) (Φ y)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) y X) = X := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : N → Q) (Φ y) :=
      Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → N) y :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hid : (fun z => Φ.symm (Φ z)) = id := funext fun z => Φ.symm_apply_apply z
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := I)
      (f := (Φ : Q → N)) (g := (Φ.symm : N → Q)) y h1 h2
    simp only [Function.comp_def] at hcomp
    rw [hid, mfderiv_id] at hcomp
    exact (congrArg (fun (L : TangentSpace I y →L[ℝ] TangentSpace I y) => L X) hcomp).symm
  have hsymm_comp' (y : N) (X : TangentSpace 𝓘(ℝ, E) y) :
      mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (Φ.symm y)
        (mfderiv 𝓘(ℝ, E) I (Φ.symm : N → Q) y X) = X := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → N) (Φ.symm y) :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : N → Q) y :=
      Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hid : (fun z => Φ (Φ.symm z)) = id := funext fun z => Φ.apply_symm_apply z
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
      (f := (Φ.symm : N → Q)) (g := (Φ : Q → N)) y h1 h2
    simp only [Function.comp_def] at hcomp
    rw [hid, mfderiv_id] at hcomp
    exact (congrArg (fun (L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y) => L X) hcomp).symm
  have hVfun : (fun s => mfderiv 𝓘(ℝ, E) I (Φ.symm : N → Q) (Φ (γ s))
      (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (γ s) (V s))) = V := by
    funext s
    exact hsymm_comp (γ s) (V s)
  have hγ' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => Φ (γ s)) t :=
    Φ.contMDiff.contMDiffAt.comp t hγ
  have hV' : DifferentiableAt ℝ
      (chartRepAt (I := 𝓘(ℝ, E)) (fun s => Φ (γ s))
        (fun s => mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (γ s) (V s)) t) t :=
    Naturality.chartRep_map_diff (I := I) (J := 𝓘(ℝ, E)) Φ γ V t
      (hγ.mdifferentiableAt (by simp)) hV
  have hnat := Naturality.covAlong_natCrossAt (I := 𝓘(ℝ, E)) (J := I) g Φ.symm
    (fun s => Φ (γ s))
    (fun s => mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (γ s) (V s)) t hγ' hV'
  have h1 := congrArg
    (fun x => mfderiv I 𝓘(ℝ, E) (Φ : Q → N) (Φ.symm (Φ (γ t))) x) hnat
  rw [hsymm_comp'] at h1
  rw [show (fun s => Φ.symm (Φ (γ s))) = γ from
    funext fun s => Φ.symm_apply_apply (γ s)] at h1
  rw [show Φ.symm (Φ (γ t)) = γ t from Φ.symm_apply_apply (γ t)] at h1
  rw [hVfun] at h1
  exact h1

end DifferentialGeometry.Geometry.Connection
