module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.ChartOperator.ManifoldFlowOrbitODE
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold _root_.Topology ContDiff


section FlatIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def RawVariationalIdentityFlat
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) (T' P' : E →L[ℝ] E) : Prop :=
  HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
    (T' (mfderiv I I (Φ_fam t : M → M) x v) + P' v) t

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem rawVariationalIdentityFlat_iff_flat_value
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) (T' P' : E →L[ℝ] E)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    RawVariationalIdentityFlat (I := I) Φ_fam t x v T' P'
      ↔ HasDerivAt (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
          (T' (mfderiv I I (Φ_fam t : M → M) x v) + P' v) t := by
  unfold RawVariationalIdentityFlat
  exact (Filter.EventuallyEq.hasDerivAt_iff
    (chartCloseDop_eventuallyEq_mfderiv_orbit (I := I) Φ_fam t x v hcontAt)).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem rawVariationalIdentityFlat_of_orbitODE_factors
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    {T' P' : E →L[ℝ] E}
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hT : HasDerivAt (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x) T' t)
    (hP : HasDerivAt (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x) P' t) :
    RawVariationalIdentityFlat (I := I) Φ_fam t x v T' P' := by
  have hDchart := chartCloseDop_hasDerivAt_clm_comp (I := I) Φ_fam (Φ_fam t x) x t hT hP
  have hEvalv :
      HasDerivAt (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
        ((T'.comp (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t)
            + (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t).comp P') v) t := by
    have := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t hDchart
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [chartCloseDop_deriv_basepoint_apply (I := I) Φ_fam t x v T' P'] at hEvalv
  exact (rawVariationalIdentityFlat_iff_flat_value (I := I) Φ_fam t x v T' P' hcontAt).2 hEvalv

end FlatIdentity

end DifferentialGeometry.Analysis.ODE

end

end

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace ODE

open Bundle Set
open scoped Manifold _root_.Topology ContDiff

open DifferentialGeometry.Geometry.Metric.DeTurck
open DifferentialGeometry.Geometry.Metric.Pullback.Evaluation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def negCovariantSlotValue
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x) : E :=
  -(leviCivitaConnection (I := I) g) (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v)

def metricTransportResidual
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  g.inner (Φ_fam t x)
      (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
        (chartESectionRepr (I := I) (Φ_fam t x)
          (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
        (mfderiv I I (Φ_fam t : M → M) x v))
      (mfderiv I I (Φ_fam t : M → M) x w)
    + g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
          (chartESectionRepr (I := I) (Φ_fam t x)
            (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
          (mfderiv I I (Φ_fam t : M → M) x w))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hcorr_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = negCovariantSlotValue (I := I) g X Φ_fam t x v
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hcorr_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = negCovariantSlotValue (I := I) g X Φ_fam t x w
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)) :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) t := by
  classical
  set α := Φ_fam t x with hα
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
  have hcorr_v' : Vflat = -nablaV + Cv := by
    rw [hcorr_v]; rfl
  have hcorr_w' : Wflat = -nablaW + Cw := by
    rw [hcorr_w]; rfl
  have h_total :=
    variational_flow_inner_total_derivative (I := I) g Φ_fam t x v w Vflat Wflat hv_flat hw_flat
  have hval :
      g.inner α Vflat dΦw + g.inner α dΦv Wflat
        = -DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) g X α dΦv dΦw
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
          = -DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) g X α dΦv dΦw := by
      rw [hnablaV, hnablaW]
      exact (Parabolic.DeTurckRicci.Pullback.Cartan.neg_lieDerivMetric_eq_neg_killing_sum (I := I) g X α dΦv dΦw).symm
    have hres : g.inner α Cv dΦw + g.inner α dΦv Cw
        = metricTransportResidual (I := I) g X Φ_fam t x v w := by
      rw [metricTransportResidual, hCv, hCw, hXα]
    rw [hslot1, hslot2, ← hcartan, ← hres]
    ring
  rwa [hval] at h_total

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_pairing_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hcorr_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = negCovariantSlotValue (I := I) g X Φ_fam t x v
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hcorr_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = negCovariantSlotValue (I := I) g X Φ_fam t x w
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)) :
    HasDerivWithinAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) (Set.Ici 0) t :=
  (variational_flow_flat_pairing_hasDerivAt (I := I) g X Φ_fam t x v w
    T'v P'v T'w P'w hv_flat hw_flat hcorr_v hcorr_w).hasDerivWithinAt

section
variable [CompactSpace M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem exists_jointFDerivWithinAt_evalForm_pullbackPart
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (Cgeom : (x : M) → (ℝ × ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (hclm : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (g_DT t).inner ((Φ_fam p.1 : M → M) x))
        (Cgeom x) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Vpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_v : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x v : E))
        (Vpush x v) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Wpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_w : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x w : E))
        (Wpush x w) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      ∃ R' : (ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivWithinAt
          (fun p : ℝ × ℝ => (g_DT t).inner ((Φ_fam p.1 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v)
            (mfderiv I I (Φ_fam p.2 : M → M) x w)) R'
          ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t) := by
  intro t ht x v w
  exact ⟨_, ((hclm t ht x).clm_apply (hpush_v t ht x v)).clm_apply (hpush_w t ht x w)⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem evalForm_pullbackPart_hasDerivWithinAt_neg_lieDerivMetric_deTurckVF
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (T'v P'v : (x : M) → TangentSpace I x → ℝ → (E →L[ℝ] E))
    (T'w P'w : (x : M) → TangentSpace I x → ℝ → (E →L[ℝ] E))
    (hv_flat : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentityFlat (I := I) Φ_fam t x v (T'v x v t) (P'v x v t))
    (hw_flat : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I x,
      RawVariationalIdentityFlat (I := I) Φ_fam t x w (T'w x w t) (P'w x w t))
    (hcorr_v : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T'v x v t) (mfderiv I I (Φ_fam t : M → M) x v) + (P'v x v t) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hcorr_w : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I x,
      (T'w x w t) (mfderiv I I (Φ_fam t : M → M) x w) + (P'w x w t) w
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x w
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                ((deTurckVF (I := I) (g_DT t) g_bg :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
                  ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w))
    (Dbase : ℝ → (x : M) → (v w : TangentSpace I x) → ℝ)
    (h_regularity_base : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w))
        (Dbase t x v w) (Set.Ici 0) t)
    (h_compat_base : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      Dbase t x v w
        = -metricTransportResidual (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w)
    (Cgeom : (x : M) → (ℝ × ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (hclm_geom : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (g_DT t).inner ((Φ_fam p.1 : M → M) x))
        (Cgeom x) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Vpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_v : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x v : E))
        (Vpush x v) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t))
    (Wpush : (x : M) → TangentSpace I x → (ℝ × ℝ) →L[ℝ] E)
    (hpush_w : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I x,
      HasFDerivWithinAt (fun p : ℝ × ℝ => (mfderiv I I (Φ_fam p.2 : M → M) x w : E))
        (Wpush x w) ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w))
        (- DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
  intro t ht x v w
  have ht0 : (0 : ℝ) ≤ t := ht.1.le
  let R : ℝ × ℝ → ℝ := fun p : ℝ × ℝ => (g_DT t).inner ((Φ_fam p.1 : M → M) x)
      (mfderiv I I (Φ_fam p.2 : M → M) x v)
      (mfderiv I I (Φ_fam p.2 : M → M) x w)
  obtain ⟨R', hR'⟩ := exists_jointFDerivWithinAt_evalForm_pullbackPart (I := I) g_DT T Φ_fam
    (Cgeom) hclm_geom (Vpush) hpush_v (Wpush) hpush_w t ht x v w
  have hdiag : HasDerivWithinAt (fun s : ℝ => R (s, s)) (R' (1, 0) + R' (0, 1))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_diagonal_hasDerivWithinAt_of_jointFDeriv R t R' hR'
  have hpart1 : HasDerivWithinAt (fun s : ℝ => R (s, t)) (R' (1, 0))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_jointFDeriv_partial_fst R t R' hR'
  have hpart2 : HasDerivWithinAt (fun s : ℝ => R (t, s)) (R' (0, 1))
      (Set.Ici (0 : ℝ)) t :=
    evalForm_jointFDeriv_partial_snd R t ht0 R' hR'
  have hbase :=
    (h_regularity_base t ht x v w).congr_deriv (h_compat_base t ht x v w)
  have hR10 : R' (1, 0)
      = -metricTransportResidual (I := I) (g_DT t)
          (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w :=
    hasDerivWithinAt_Ici_unique ht0 hpart1 hbase
  have hpush :=
    DifferentialGeometry.Analysis.ODE.variational_flow_flat_pairing_hasDerivWithinAt
    (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w
    (T'v x v t) (P'v x v t) (T'w x w t) (P'w x w t)
    (hv_flat t ht x v) (hw_flat t ht x w) (hcorr_v t ht x v) (hcorr_w t ht x w)
  have hR01 : R' (0, 1)
      = -DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
          + metricTransportResidual (I := I) (g_DT t)
              (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w :=
    hasDerivWithinAt_Ici_unique ht0 hpart2 hpush
  have hsum : R' (1, 0) + R' (0, 1)
      = -DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w) := by
    rw [hR10, hR01]; ring
  rw [hsum] at hdiag
  exact hdiag

end

end ODE
end Analysis
end DifferentialGeometry
