module

public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.ChartOperator.ManifoldFlowOrbitODE
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.EuclideanVariationalODE
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.VariationalEquation.FlatPairing

@[expose] public section

section
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold _root_.Topology ContDiff

open DifferentialGeometry.Analysis.ODE.Flow

section FactorProducers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
theorem chartCloseFderiv_eq_eucl_comp_trivToE
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ)
    (Φ_eucl : E → ℝ → E)
    (hx_source : x ∈ (chartAt H α).source)
    (heucl_diff : DifferentiableAt ℝ (fun z => Φ_eucl z s) (extChartAt I α x))
    (hagree : (fun y => extChartAt I α ((Φ_fam s : M → M) y))
      =ᶠ[𝓝 x] (fun y => Φ_eucl (extChartAt I α y) s)) :
    chartCloseFderiv (I := I) Φ_fam α x s
      = (fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I α x)).comp
          (trivToE (I := I) α x) := by
  unfold chartCloseFderiv
  have hmfeq : mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I α ((Φ_fam s : M → M) y)) x
      = mfderiv I 𝓘(ℝ, E) (fun y => Φ_eucl (extChartAt I α y) s) x :=
    Filter.EventuallyEq.mfderiv_eq hagree
  rw [hmfeq]
  have hsrc_eq : mfderiv I 𝓘(ℝ, E) (extChartAt I α) x = trivToE (I := I) α x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx_source).symm
  have hext_diff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) x :=
    mdifferentiableAt_extChartAt (I := I) hx_source
  have heucl_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => Φ_eucl z s)
      (extChartAt I α x) :=
    heucl_diff.mdifferentiableAt
  have hchain :
      mfderiv I 𝓘(ℝ, E) ((fun z => Φ_eucl z s) ∘ (extChartAt I α)) x
        = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => Φ_eucl z s) (extChartAt I α x)).comp
            (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) :=
    mfderiv_comp x heucl_mdiff hext_diff
  have hcompfun : (fun y => Φ_eucl (extChartAt I α y) s)
      = (fun z => Φ_eucl z s) ∘ (extChartAt I α) := rfl
  rw [hcompfun, hchain, hsrc_eq]
  rw [mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
theorem chartCloseFderiv_hasDerivAt_of_eucl
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (t : ℝ)
    (Φ_eucl : E → ℝ → E) {D'_eucl : E →L[ℝ] E}
    (hx_source : x ∈ (chartAt H α).source)
    (heucl : HasDerivAt (fun s : ℝ => fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I α x))
      D'_eucl t)
    (heucl_diff : ∀ᶠ s : ℝ in 𝓝 t,
      DifferentiableAt ℝ (fun z => Φ_eucl z s) (extChartAt I α x))
    (hagree : ∀ᶠ s : ℝ in 𝓝 t,
      (fun y => extChartAt I α ((Φ_fam s : M → M) y))
        =ᶠ[𝓝 x] (fun y => Φ_eucl (extChartAt I α y) s)) :
    HasDerivAt (chartCloseFderiv (I := I) Φ_fam α x)
      (D'_eucl.comp (trivToE (I := I) α x)) t := by
  have hpost : HasDerivAt
      (fun s : ℝ => (fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I α x)).comp (trivToE (I := I) α x))
      (D'_eucl.comp (trivToE (I := I) α x)) t := by
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using
      heucl.clm_comp (hasDerivAt_const t (trivToE (I := I) α x))
  have hev : (fun s : ℝ => chartCloseFderiv (I := I) Φ_fam α x s)
      =ᶠ[𝓝 t] (fun s : ℝ =>
        (fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I α x)).comp (trivToE (I := I) α x)) := by
    filter_upwards [heucl_diff, hagree] with s hsd hsa
    exact chartCloseFderiv_eq_eucl_comp_trivToE (I := I) Φ_fam α x s Φ_eucl hx_source hsd hsa
  exact hpost.congr_of_eventuallyEq hev

section MovingTrivInverse

variable [CompleteSpace E]

omit [CompleteSpace E] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartMovingTriv_basepoint_isUnit (α : M) :
    IsUnit (chartMovingTriv (I := I) α (extChartAt I α α)) := by
  have h1 : chartMovingTriv (I := I) α (extChartAt I α α) = (1 : E →L[ℝ] E) := by
    ext v
    simpa using chartMovingTriv_basepoint (I := I) α v
  rw [h1]
  exact isUnit_one

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] in
theorem chartCloseTriv_eq_ringInverse_chartMovingTriv
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ)
    (hsrc : (Φ_fam s : M → M) x ∈ (chartAt H α).source) :
    chartCloseTriv (I := I) Φ_fam α x s
      = Ring.inverse (chartMovingTriv (I := I) α (extChartAt I α ((Φ_fam s : M → M) x))) := by
  set b : M := (Φ_fam s : M → M) x with hb_def
  have hbase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hsrc
  have hbsymm : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv (by simpa [extChartAt_source] using hsrc)
  have hmul : chartMovingTriv (I := I) α (extChartAt I α b)
      * chartCloseTriv (I := I) Φ_fam α x s = 1 := by
    rw [ContinuousLinearMap.mul_def]; ext w
    change chartMovingTriv (I := I) α (extChartAt I α b)
        (chartCloseTriv (I := I) Φ_fam α x s w) = w
    unfold chartCloseTriv chartMovingTriv
    rw [hbsymm]
    exact (trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) hbase w
  have hmul' : chartCloseTriv (I := I) Φ_fam α x s
      * chartMovingTriv (I := I) α (extChartAt I α b) = 1 := by
    rw [ContinuousLinearMap.mul_def]; ext w
    change chartCloseTriv (I := I) Φ_fam α x s
        (chartMovingTriv (I := I) α (extChartAt I α b) w) = w
    unfold chartCloseTriv chartMovingTriv
    rw [hbsymm]
    exact (trivializationAt E (TangentSpace (I)) (α)).symmL_continuousLinearMapAt (R := ℝ) hbase w
  have hunit : IsUnit (chartMovingTriv (I := I) α (extChartAt I α b)) :=
    isUnit_iff_exists_and_exists.mpr
      ⟨⟨chartCloseTriv (I := I) Φ_fam α x s, hmul⟩, ⟨chartCloseTriv (I := I) Φ_fam α x s, hmul'⟩⟩
  symm
  calc Ring.inverse (chartMovingTriv (I := I) α (extChartAt I α b))
      = Ring.inverse (chartMovingTriv (I := I) α (extChartAt I α b))
          * (chartMovingTriv (I := I) α (extChartAt I α b)
              * chartCloseTriv (I := I) Φ_fam α x s) := by rw [hmul, mul_one]
    _ = (Ring.inverse (chartMovingTriv (I := I) α (extChartAt I α b))
          * chartMovingTriv (I := I) α (extChartAt I α b))
          * chartCloseTriv (I := I) Φ_fam α x s := by rw [mul_assoc]
    _ = chartCloseTriv (I := I) Φ_fam α x s := by
          rw [Ring.inverse_mul_cancel _ hunit, one_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseTriv_hasDerivAt_of_movingTriv
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) {g' : E →L[ℝ] E}
    (hg : HasDerivAt
      (fun s : ℝ => chartMovingTriv (I := I) (Φ_fam t x)
        (extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) x))) g' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    HasDerivAt (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x)
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
          (1 : E →L[ℝ] E) (1 : E →L[ℝ] E)) g') t := by
  classical
  set α : M := Φ_fam t x with hα
  have ht_self : (Φ_fam t : M → M) x = α := rfl
  have hbase_eq : (fun s : ℝ => chartMovingTriv (I := I) α
        (extChartAt I α ((Φ_fam s : M → M) x))) t
      = chartMovingTriv (I := I) α (extChartAt I α α) := by
    simp only [ht_self]
  have hunit1 : chartMovingTriv (I := I) α (extChartAt I α α) = (1 : E →L[ℝ] E) := by
    ext v; simpa using chartMovingTriv_basepoint (I := I) α v
  have hinv_fderiv : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (1 : E →L[ℝ] E) (1 : E →L[ℝ] E))
      (chartMovingTriv (I := I) α (extChartAt I α α)) := by
    have hu : (chartMovingTriv (I := I) α (extChartAt I α α)) = ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
      by rw [hunit1]; rfl
    rw [hu]
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := E →L[ℝ] E) (1 : (E →L[ℝ] E)ˣ)
    simpa using this
  have hgt_eq : (fun s : ℝ => chartMovingTriv (I := I) α
        (extChartAt I α ((Φ_fam s : M → M) x))) t
      = chartMovingTriv (I := I) α (extChartAt I α α) := hbase_eq
  have hchain : HasDerivAt
      (fun s : ℝ => Ring.inverse (chartMovingTriv (I := I) α
        (extChartAt I α ((Φ_fam s : M → M) x))))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
          (1 : E →L[ℝ] E) (1 : E →L[ℝ] E)) g') t := by
    have := (hgt_eq ▸ hinv_fderiv).comp_hasDerivAt t hg
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hmem : ∀ᶠ s : ℝ in 𝓝 t,
      (Φ_fam s : M → M) x ∈ (chartAt H α).source :=
    flow_orbit_eventually_mem_chartAt_source (I := I) Φ_fam t x hcontAt
  have hev : (chartCloseTriv (I := I) Φ_fam α x)
      =ᶠ[𝓝 t] (fun s : ℝ => Ring.inverse (chartMovingTriv (I := I) α
        (extChartAt I α ((Φ_fam s : M → M) x)))) := by
    filter_upwards [hmem] with s hs
    exact chartCloseTriv_eq_ringInverse_chartMovingTriv (I := I) Φ_fam α x s hs
  exact hchain.congr_of_eventuallyEq hev

end MovingTrivInverse

end FactorProducers

end DifferentialGeometry.Analysis.ODE
end
end

section
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace ODE

open Bundle Set
open scoped Manifold _root_.Topology ContDiff
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.RicciFlow.Pullback

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem leviCivita_basepoint_eq_rawFderiv_add_corrections
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π y : M, TangentSpace I y) (w : TangentSpace I α)
    (hα : α ∈ chartLeviCivitaGoodSet (I := I) α)
    (hX : MDiffAt (T% X) α)
    (hRdiff : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    (leviCivitaConnection (I := I) g) X α w
      = (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) α).symm
          (fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α)
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) α w)
            + movingTrivCorrection (I := I) α X
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) α w)
            + christoffelCorrection (I := I) g α α
                (chartESectionRepr (I := I) α X α) w) := by
  classical
  have hbridge :
      trivFromE (I := I) α α (chartLeviCivitaInnerCLM (I := I) g α X α w)
        = (leviCivitaConnection (I := I) g) X α w :=
    trivFromE_innerCLM_eq_leviCivita_at_orbit (I := I) g X α w hα hX
  rw [trivFromE_self_apply] at hbridge
  rw [← hbridge]
  have h := chartLeviCivitaInnerCLM_basepoint_eq_rawFderiv_add_corrections
    (I := I) g α X w hRdiff hCdiff
  rw [Geometry.Connection.trivToE_self_apply] at h
  rw [h]

end Bridge

section MainPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_paired_residual_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hflatval_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x v)))
    (hflatval_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x w)))
    (hbridge_v :
      (leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
        = (fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x v))
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hbridge_w :
      (leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x w)
        = (fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)) :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) t := by
  classical
  set α := Φ_fam t x with hα_def
  set dΦv : TangentSpace I α := mfderiv I I (Φ_fam t : M → M) x v with hdΦv
  set dΦw : TangentSpace I α := mfderiv I I (Φ_fam t : M → M) x w with hdΦw
  set Vflat : TangentSpace I α := T'v dΦv + P'v v with hVflat
  set Wflat : TangentSpace I α := T'w dΦw + P'w w with hWflat
  set Xα : E := chartESectionRepr (I := I) α (X : ∀ y : M, TangentSpace I y) α with hXα
  set nablaV : TangentSpace I α :=
    (leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) α dΦv with hnablaV
  set nablaW : TangentSpace I α :=
    (leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) α dΦw with hnablaW
  set Cv : TangentSpace I α := christoffelCorrection (I := I) g α α Xα dΦv with hCv
  set Cw : TangentSpace I α := christoffelCorrection (I := I) g α α Xα dΦw with hCw
  set Fv : TangentSpace I α :=
    fderiv ℝ (chartRawRepr (I := I) α (X : ∀ y : M, TangentSpace I y))
        (extChartAt I α α) dΦv
      + movingTrivCorrection (I := I) α (X : ∀ y : M, TangentSpace I y) dΦv with hFv
  set Fw : TangentSpace I α :=
    fderiv ℝ (chartRawRepr (I := I) α (X : ∀ y : M, TangentSpace I y))
        (extChartAt I α α) dΦw
      + movingTrivCorrection (I := I) α (X : ∀ y : M, TangentSpace I y) dΦw with hFw
  have hVflat_eq : Vflat = -Fv := hflatval_v
  have hWflat_eq : Wflat = -Fw := hflatval_w
  have hbr_v : nablaV = Fv + Cv := hbridge_v
  have hbr_w : nablaW = Fw + Cw := hbridge_w
  have hcorr_v' : Vflat = -nablaV + Cv := by
    rw [hVflat_eq, hbr_v]; abel
  have hcorr_w' : Wflat = -nablaW + Cw := by
    rw [hWflat_eq, hbr_w]; abel
  have h_total :=
    variational_flow_inner_total_derivative (I := I) g Φ_fam t x v w Vflat Wflat hv_flat hw_flat
  have hval :
      g.inner α Vflat dΦw + g.inner α dΦv Wflat
        = -lieDerivMetric (I := I) g X α dΦv dΦw
          + metricTransportResidual (I := I) g X Φ_fam t x v w := by
    have hbil1 : (g.inner α) (-nablaV + Cv)
        = -(g.inner α) nablaV + (g.inner α) Cv := by
      rw [ContinuousLinearMap.map_add (g.inner α) _ _,
        ContinuousLinearMap.map_neg (g.inner α) _]
    have hslot1 : g.inner α Vflat dΦw
        = -g.inner α nablaV dΦw + g.inner α Cv dΦw := by
      rw [hcorr_v', hbil1, add_apply,
        neg_apply]
    have hslot2 : g.inner α dΦv Wflat
        = -g.inner α dΦv nablaW + g.inner α dΦv Cw := by
      rw [hcorr_w', ContinuousLinearMap.map_add (g.inner α dΦv) _ _,
        ContinuousLinearMap.map_neg (g.inner α dΦv) _]
    have hcartan :
        -g.inner α nablaV dΦw + -g.inner α dΦv nablaW
          = -lieDerivMetric (I := I) g X α dΦv dΦw := by
      rw [hnablaV, hnablaW]
      exact (neg_lieDerivMetric_eq_neg_killing_sum (I := I) g X α dΦv dΦw).symm
    have hres : g.inner α Cv dΦw + g.inner α dΦv Cw
        = metricTransportResidual (I := I) g X Φ_fam t x v w := by
      rw [metricTransportResidual, hCv, hCw, hXα]
    rw [hslot1, hslot2, ← hcartan, ← hres]
    ring
  rwa [hval] at h_total

end MainPairing

end ODE
end Analysis
end DifferentialGeometry
end
end

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold _root_.Topology ContDiff NNReal

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.ODE.Flow
open DifferentialGeometry.RicciFlow.DeTurck

section Discharge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem hasDerivAt_partialSpatialFderiv_of_isLocalFlow_at_chart
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiff ℝ ∞ (uncurry f))
    {U : Set (E × ℝ)} (hUopen : IsOpen U) (hΦsmooth : ContDiffOn ℝ ∞ Φ U)
    (α x : M) {t : ℝ}
    (hxsU : (extChartAt I α x, t) ∈ U)
    (hx : extChartAt I α x ∈ Metric.ball x₀ r) (ht : t ∈ Ioo tmin tmax) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fun z => (fun z' s' => Φ (z', s')) z s)
        (extChartAt I α x))
      ((fderiv ℝ (f t) (Φ (extChartAt I α x, t))).comp
        (fderiv ℝ (fun z => Φ (z, t)) (extChartAt I α x))) t :=
  IsLocalFlow.hasDerivAt_partial_spatial_fderiv hΦ hf hUopen hΦsmooth hxsU hx ht

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem hagree_of_spatial_chart_realisation
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (t : ℝ) (Φ_eucl : E → ℝ → E)
    (hreal : ∀ᶠ s : ℝ in 𝓝 t, ∀ᶠ y : M in 𝓝 x,
      (Φ_fam s : M → M) y = (extChartAt I α).symm (Φ_eucl (extChartAt I α y) s)
        ∧ Φ_eucl (extChartAt I α y) s ∈ (extChartAt I α).target) :
    ∀ᶠ s : ℝ in 𝓝 t,
      (fun y => extChartAt I α ((Φ_fam s : M → M) y))
        =ᶠ[𝓝 x] (fun y => Φ_eucl (extChartAt I α y) s) := by
  filter_upwards [hreal] with s hs
  filter_upwards [hs] with y hy
  obtain ⟨hpt, htgt⟩ := hy
  rw [hpt, (extChartAt I α).right_inv htgt]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem chartMovingTriv_orbit_hasDerivAt_of_chartJet
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (t : ℝ)
    {G' : E →L[ℝ] (E →L[ℝ] E)} {velocityChart : E}
    (hGfd : HasFDerivAt (fun z => chartMovingTriv (I := I) α z) G'
      (extChartAt I α ((Φ_fam t : M → M) x)))
    (hc : HasDerivAt (fun s : ℝ => extChartAt I α ((Φ_fam s : M → M) x)) velocityChart t) :
    HasDerivAt (fun s : ℝ => chartMovingTriv (I := I) α
        (extChartAt I α ((Φ_fam s : M → M) x))) (G' velocityChart) t := by
  change HasDerivAt
    ((fun z => chartMovingTriv (I := I) α z) ∘
      fun s : ℝ => extChartAt I α ((Φ_fam s : M → M) x))
    (G' velocityChart) t
  exact hGfd.comp_hasDerivAt t hc

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseFactors_of_chart_realisation
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (x : M) (t : ℝ)
    (Φ_eucl : E → ℝ → E) {D'_eucl g' : E →L[ℝ] E}
    (hx_source : x ∈ (chartAt H (Φ_fam t x)).source)
    (heucl : HasDerivAt
      (fun s : ℝ => fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I (Φ_fam t x) x)) D'_eucl t)
    (heucl_diff : ∀ᶠ s : ℝ in 𝓝 t,
      DifferentiableAt ℝ (fun z => Φ_eucl z s) (extChartAt I (Φ_fam t x) x))
    (hagree : ∀ᶠ s : ℝ in 𝓝 t,
      (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y))
        =ᶠ[𝓝 x] (fun y => Φ_eucl (extChartAt I (Φ_fam t x) y) s))
    (hg : HasDerivAt
      (fun s : ℝ => chartMovingTriv (I := I) (Φ_fam t x)
        (extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) x))) g' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    HasDerivAt (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x)
        ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
            (1 : E →L[ℝ] E) (1 : E →L[ℝ] E)) g') t
      ∧ HasDerivAt (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x)
          (D'_eucl.comp (trivToE (I := I) (Φ_fam t x) x)) t := by
  refine ⟨chartCloseTriv_hasDerivAt_of_movingTriv (I := I) Φ_fam t x hg hcontAt, ?_⟩
  exact chartCloseFderiv_hasDerivAt_of_eucl (I := I) Φ_fam (Φ_fam t x) x t Φ_eucl
    hx_source heucl heucl_diff hagree

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem rawVariationalIdentityFlat_of_chart_realisation
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (x : M) (t : ℝ) (v : TangentSpace I x)
    (Φ_eucl : E → ℝ → E) {D'_eucl g' : E →L[ℝ] E}
    (hx_source : x ∈ (chartAt H (Φ_fam t x)).source)
    (heucl : HasDerivAt
      (fun s : ℝ => fderiv ℝ (fun z => Φ_eucl z s) (extChartAt I (Φ_fam t x) x)) D'_eucl t)
    (heucl_diff : ∀ᶠ s : ℝ in 𝓝 t,
      DifferentiableAt ℝ (fun z => Φ_eucl z s) (extChartAt I (Φ_fam t x) x))
    (hagree : ∀ᶠ s : ℝ in 𝓝 t,
      (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y))
        =ᶠ[𝓝 x] (fun y => Φ_eucl (extChartAt I (Φ_fam t x) y) s))
    (hg : HasDerivAt
      (fun s : ℝ => chartMovingTriv (I := I) (Φ_fam t x)
        (extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) x))) g' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    RawVariationalIdentityFlat (I := I) Φ_fam t x v
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
          (1 : E →L[ℝ] E) (1 : E →L[ℝ] E)) g')
      (D'_eucl.comp (trivToE (I := I) (Φ_fam t x) x)) := by
  obtain ⟨hT, hP⟩ := chartCloseFactors_of_chart_realisation (I := I) Φ_fam x t Φ_eucl
    hx_source heucl heucl_diff hagree hg hcontAt
  exact rawVariationalIdentityFlat_of_orbitODE_factors (I := I) Φ_fam t x v hcontAt hT hP

end Discharge

section PairedResidualDischarge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem leviCivita_flowerScalepoint_eq_chartFderiv_add_corrections
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (u : TangentSpace I x)
    (hα : (Φ_fam t x) ∈ chartLeviCivitaGoodSet (I := I) (Φ_fam t x))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x))) :
    (leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x u)
      = (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (Φ_fam t x)).symm
          ((fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (Φ_fam t x))
                (mfderiv I I (Φ_fam t : M → M) x u))
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv (I := I) (Φ_fam t x))
                  (mfderiv I I (Φ_fam t : M → M) x u)))
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x u)) :=
  leviCivita_basepoint_eq_rawFderiv_add_corrections (I := I) g (Φ_fam t x)
    (X : ∀ y : M, TangentSpace I y) (mfderiv I I (Φ_fam t : M → M) x u)
    hα (X.mdifferentiableAt) hRdiff hCdiff

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_paired_residual_of_chart_realisation
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hα : (Φ_fam t x) ∈ chartLeviCivitaGoodSet (I := I) (Φ_fam t x))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hflatval_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x v)))
    (hflatval_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = -(fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)
            + movingTrivCorrection (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y)
                (mfderiv I I (Φ_fam t : M → M) x w))) :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) t :=
  variational_flow_flat_paired_residual_hasDerivAt (I := I) g X Φ_fam t x v w
    T'v P'v T'w P'w hv_flat hw_flat hflatval_v hflatval_w
    (by
      simpa only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply,
        tangentSpaceModelContinuousLinearEquiv_apply,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] using
          leviCivita_flowerScalepoint_eq_chartFderiv_add_corrections
            (I := I) g X Φ_fam t x v hα hRdiff hCdiff)
    (by
      simpa only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply,
        tangentSpaceModelContinuousLinearEquiv_apply,
        DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_symm_apply] using
          leviCivita_flowerScalepoint_eq_chartFderiv_add_corrections
            (I := I) g X Φ_fam t x w hα hRdiff hCdiff)

end PairedResidualDischarge

end DifferentialGeometry.Analysis.ODE
