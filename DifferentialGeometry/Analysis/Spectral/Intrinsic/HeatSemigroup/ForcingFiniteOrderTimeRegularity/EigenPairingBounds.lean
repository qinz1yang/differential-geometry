module

public import DifferentialGeometry.Analysis.Integration.L2.Parametric.FiniteOrderRegularity
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.DeTurckRemainderPathTimeJet.FiniteOrderPairing
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.TimeDerivativeWithin

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (lowerAllUpperIndices_apply)
open DifferentialGeometry.Analysis.Integration DifferentialGeometry.Analysis.Sobolev.CSupTensor
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs
    DifferentialGeometry.RicciFlow

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem smoothCcTensor_path_toFun_contDiffWithinAt
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ} {N : WithTop ℕ∞}
    (Sfam : ℝ → SmoothCcTensor g₀ 0 2)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) N
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T))
    (x : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContDiffWithinAt ℝ N (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t := by
  have harg : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) N (fun u : ℝ => (x, u))
      (Set.Icc (0 : ℝ) T) :=
    (contMDiffOn_const (c := x)).prodMk contMDiffOn_id
  have hmaps : Set.MapsTo (fun u : ℝ => (x, u)) (Set.Icc (0 : ℝ) T)
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := fun u hu => ⟨Set.mem_univ _, hu⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) N
      (fun s : ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) x ((Sfam s).toSection x))
      (Set.Icc (0 : ℝ) T) :=
    hSfam.comp harg hmaps
  have h2 := (Bundle.contMDiffWithinAt_totalSpace_iff
    (F := DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)
    (IB := I) (IM := 𝓘(ℝ, ℝ))).mp (h1 t ht) |>.2
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h2
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) x with he
  have hxbase : x ∈ e.baseSet := by
    rw [he]
    change x ∈ ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y) x).baseSet) ∩
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y) x).baseSet)
    refine ⟨?_, ?_⟩ <;>
      · change x ∈ (trivializationAt E (TangentSpace I) x).baseSet
        rw [show (trivializationAt E (TangentSpace I) x).baseSet = (chartAt H x).source from
          TangentBundle.trivializationAt_baseSet (I := I) x]
        exact mem_chart_source H x
  set L : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E :=
    (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModelL (𝕜 := ℝ) 0 2 x).comp (e.symmL ℝ x) with hL
  have hLeq : ∀ s : ℝ, L ((e ⟨x, (Sfam s).toSection x⟩).2) = (Sfam s).toFun x := by
    intro s
    have h3 : e.continuousLinearMapAt ℝ x ((Sfam s).toSection x)
        = (e ⟨x, (Sfam s).toSection x⟩).2 := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ hxbase]
    rw [hL, ContinuousLinearMap.comp_apply, ← h3,
      Bundle.Trivialization.symmL_continuousLinearMapAt _ hxbase]
    rfl
  have h4 : ContDiffWithinAt ℝ N (fun s : ℝ => L ((e ⟨x, (Sfam s).toSection x⟩).2))
      (Set.Icc (0 : ℝ) T) t :=
    L.contDiff.comp_contDiffWithinAt h2
  exact h4.congr (fun s _ => (hLeq s).symm) (hLeq t).symm

section FiniteOrderReconJetEnergy

open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
private theorem partialSnd_set_contMDiffOn_Icc_finiteOrder
    (f : M → ℝ → ℝ) {T : ℝ} (U : Set M) (N : ℕ)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ((N : WithTop ℕ∞) + 1)
      (fun p : M × ℝ => f p.1 p.2) (U ×ˢ Set.Icc (0 : ℝ) T)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (N : WithTop ℕ∞)
      (fun p : M × ℝ => derivWithin (fun s => f p.1 s) (Set.Icc (0 : ℝ) T) p.2)
      (U ×ˢ Set.Icc (0 : ℝ) T) := by
  simpa only [iteratedDerivWithin_one] using
    (ContMDiffOn.iterated_time_derivWithin (I := I) (F := ℝ)
      (f := f) (U := U) (T := T) (N := N) (j := 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hf))

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem iteratedPartialSnd_set_contMDiffOn_Icc_finiteOrder
    {T : ℝ} (U : Set M) :
    ∀ (j : ℕ) (f : M → ℝ → ℝ) (N : ℕ),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ((N + j : ℕ) : WithTop ℕ∞)
        (fun p : M × ℝ => f p.1 p.2) (U ×ˢ Set.Icc (0 : ℝ) T) →
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (N : WithTop ℕ∞)
        (fun p : M × ℝ => iteratedDerivWithin j (fun s => f p.1 s) (Set.Icc (0 : ℝ) T) p.2)
        (U ×ˢ Set.Icc (0 : ℝ) T) := by
  intro j f N hf
  exact ContMDiffOn.iterated_time_derivWithin (I := I) (F := ℝ)
    (f := f) (U := U) (T := T) (N := N) (j := j) hf

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem vec_iteratedPartialSnd_set_contMDiffOn_Icc_finiteOrder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (U : Set M) (hT : 0 < T) (Vf : M → ℝ → V) (j N : ℕ)
    (hVf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ((N + j : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ => Vf p.1 p.2) (U ×ˢ Set.Icc (0 : ℝ) T)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) (N : WithTop ℕ∞)
      (fun p : M × ℝ => iteratedDerivWithin j (fun s => Vf p.1 s) (Set.Icc (0 : ℝ) T) p.2)
      (U ×ˢ Set.Icc (0 : ℝ) T) := by
  refine (fun _ : 0 < T => ?_) hT
  exact ContMDiffOn.iterated_time_derivWithin (I := I) (F := V)
    (f := Vf) (U := U) (T := T) (N := N) (j := j) hVf

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem contMDiffWithinAt_section_apply_prod_ofOrder_local {N : WithTop ℕ∞} : ∀ (n : ℕ)
    {s : Set (M × ℝ)} {p₀ : M × ℝ}
    (T : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I p.1)
    (_hT : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)) N
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)
        (E := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I x) p.1 (T p)) s p₀)
    (v : Fin n → ∀ p : M × ℝ, TangentSpace I p.1)
    (_hv : ∀ i, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) N
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) p.1 (v i p)) s p₀),
    ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
      (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (T p) (fun i => v i p)) s p₀
  | 0, s, p₀, T, hT, v, _hv => by
    have hT_at := (Bundle.contMDiffWithinAt_totalSpace_iff
      (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
      (E := fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y)
      (IB := I) (IM := I.prod 𝓘(ℝ, ℝ))).mp hT |>.2
    have hcurry :
        ContMDiff 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) 𝓘(ℝ, ℝ) N
          (continuousMultilinearCurryFin0 ℝ E ℝ) :=
      (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearMap.contMDiff
    have hcomp :
        ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) N
          (fun p : M × ℝ =>
            (continuousMultilinearCurryFin0 ℝ E ℝ)
              ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
                (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y) p₀.1 ⟨p.1, T p⟩).2)) s p₀ :=
      hcurry.contMDiffAt.comp_contMDiffWithinAt p₀ hT_at
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with p
      rw [trivializationAt_tensor0SBundle_zero_fibre (I := I) (M := M) (fun _ : M => T p) p₀.1 p.1]
      have hev : (continuousMultilinearCurryFin0 ℝ E ℝ)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => E) ((T p) 0)) = (T p) 0 := by
        change (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => E) ((T p) 0)) 0 = (T p) 0
        rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hev]
      have huniq : (fun i : Fin 0 => v i p) = (0 : Fin 0 → E) := Subsingleton.elim _ _
      rw [huniq]
      rfl
    · rw [trivializationAt_tensor0SBundle_zero_fibre (I := I) (M := M) (fun _ : M => T p₀) p₀.1
      p₀.1]
      have hev : (continuousMultilinearCurryFin0 ℝ E ℝ)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => E) ((T p₀) 0)) = (T p₀) 0 := by
        change (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => E) ((T p₀) 0)) 0 = (T p₀) 0
        rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hev]
      have huniq : (fun i : Fin 0 => v i p₀) = (0 : Fin 0 → E) := Subsingleton.elim _ _
      rw [huniq]
      rfl
  | n + 1, s, p₀, T, hT, v, hv => by
    have hCurry := contMDiffWithinAt_tensor0SCurry_prod (I := I) (M := M) T hT
    have hApplied : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)) N
        (fun p : M × ℝ =>
          TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)
            (E := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I x) p.1
            ((tensor0SCurry (I := I) (M := M) n p.1 (T p)) (v 0 p))) s p₀ :=
      ContMDiffWithinAt.clm_bundle_apply (𝕜 := ℝ) (n := N)
        (F₁ := E) (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel n ℝ E)
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace n I x)
        (IM := I.prod 𝓘(ℝ, ℝ)) (IB := I)
        (b := Prod.fst) (ϕ := fun p : M × ℝ => tensor0SCurry (I := I) (M := M) n p.1 (T p))
        (v := fun p : M × ℝ => v 0 p)
        hCurry (hv 0)
    have hRec := contMDiffWithinAt_section_apply_prod_ofOrder_local n
      (s := s) (p₀ := p₀)
      (fun p : M × ℝ => (tensor0SCurry (I := I) (M := M) n p.1 (T p)) (v 0 p))
      hApplied
      (fun (i : Fin n) (p : M × ℝ) => v i.succ p)
      (fun i => hv i.succ)
    refine hRec.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with p
      rw [tensor0S_curry_apply_eval]
      refine Eq.symm ?_
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [Fin.cons_zero]
      · intro k; simp [Fin.cons_succ]
    · rw [tensor0S_curry_apply_eval]
      refine Eq.symm ?_
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [Fin.cons_zero]
      · intro k; simp [Fin.cons_succ]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
private lemma tensorInnerPointwise_abs_le_half_selfInner_add
    (g : SmoothRiemannianMetric I M) (x : M)
    (V W : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E) :
    |DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x V W| ≤
      (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x V V +
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x W W)
        / 2 := by
  have hexp : ∀ c : ℝ,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (V + c • W) (V + c • W) =
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x V V +
          c * DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x V W +
          (c * DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 x W V +
            c * (c * DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
              (I := I) (M := M) g 0 2 x W W)) := by
    intro c
    rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_add_left,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_add_right,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_add_right,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_right,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_left,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_left,
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_right]
  have hsymm := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_symm
    (I := I) (M := M) g 0 2 x V W
  have hplus := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_nonneg
    (I := I) (M := M) g 0 2 x (V + (1 : ℝ) • W)
  have hminus := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_nonneg
    (I := I) (M := M) g 0 2 x (V + (-1 : ℝ) • W)
  rw [hexp 1] at hplus
  rw [hexp (-1)] at hminus
  rw [← hsymm] at hplus hminus
  refine abs_le.mpr ⟨by linarith, by linarith⟩

set_option backward.isDefEq.respectTransparency false in
private lemma eigenvectorSmooth_selfInner_integral_eq_one
    (g₀ : SmoothRiemannianMetric I M)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        ((Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth
          (I := I) (M := M) g₀ 0 2 i).toFun x)
        ((Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth
          (I := I) (M := M) g₀ 0 2 i).toFun x)
      ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀))
      = 1 := by
  classical
  set eig := Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g₀ 0 2 i
    with heig
  have h1 : (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
        (I := I) (M := M) g₀ 0 2 x (eig.toFun x) (eig.toFun x)
      ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀))
      = ⟪eig, eig⟫_ℝ := by
    rw [SmoothCcTensor.inner_def]
    rfl
  rw [h1, ← SmoothCcTensor.inner_toL2 (g := g₀) (r := 0) (s := 2) eig eig,
    real_inner_self_eq_norm_sq]
  have h4 : SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) eig =
      Spectral.Tensor.Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2) i := by
    rw [SmoothCcTensor.toL2_apply (g := g₀) (r := 0) (s := 2) eig]
    exact Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g₀ 0 2 i
  rw [h4,
    (Spectral.Tensor.Spectrum.tensorResolventEigenbasisVec_orthonormal
      (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)).1 i]
  norm_num

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem tensorRSModel_selfPairing_continuousOn_local
    (g : SmoothRiemannianMetric I M) {S : Set (M × ℝ)}
    (W : M × ℝ → DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
    (hW : ContinuousOn
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))) S) :
    ContinuousOn
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 2 p.1
          (W p) (W p)) S := by
  have hψ : ContinuousOn
      (fun p : M × ℝ => TotalSpace.mk'
        (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ] ℝ)
        (E := fun x : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x →L[ℝ] ℝ) p.1
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.1))
      S :=
    ((Tensor.ChartTensor.Inner.tensorRSRiemannianInnerCLM_continuous
      (I := I) (M := M) g 0 2).comp continuous_fst).continuousOn
  have happ : ContinuousOn
      (fun p : M × ℝ => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.1
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.1
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))))
      S :=
    ContinuousOn.clm_bundle_apply₂ (F₁ := DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
      (F₂ := DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E) (F₃ := ℝ)
      (b := fun p : M × ℝ => p.1) hψ hW hW
  have hscalar : ContinuousOn
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.1
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p)))
      S := by
    intro p hp
    exact ((FiberBundle.continuousWithinAt_totalSpace ℝ
      (fun p : M × ℝ => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.1
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.1
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (W p))))).mp (happ p hp)).2
  refine hscalar.congr ?_
  intro p _
  dsimp only
  have hof : ∀ f : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E,
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (I := I) (x := p.1) f) = f :=
    fun f => (DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 p.1).apply_symm_apply f
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM_apply,
    hof]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem smoothCcTensorPath_timeJet_selfPairing_continuousOn
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (kk j : ℕ) (hj : j ≤ kk)
    (Sfam : ℝ → SmoothCcTensor g₀ 0 2)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E))
      ((kk : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T)) :
    ContinuousOn
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 p.1
          (iteratedDerivWithin j (fun s => (Sfam s).toFun p.1) (Set.Icc (0 : ℝ) T) p.2)
          (iteratedDerivWithin j (fun s => (Sfam s).toFun p.1) (Set.Icc (0 : ℝ) T) p.2))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := by
  classical
  set jetD : M → ℝ → DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E :=
    fun x t => iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t
    with hjetD
  have hbaseRS : ∀ (α : M) (x : M), x ∈ (chartAt H α).source →
      x ∈ (trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α).baseSet := by
    intro α x hx
    change x ∈ ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y) α).baseSet) ∩
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y) α).baseSet)
    refine ⟨?_, ?_⟩ <;>
      · change x ∈ (trivializationAt E (TangentSpace I) α).baseSet
        rw [show (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source from
          TangentBundle.trivializationAt_baseSet (I := I) α]
        exact hx
  have hfiberSec : ∀ x : M, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ContDiffWithinAt ℝ ((kk : ℕ) : WithTop ℕ∞) (fun s => (Sfam s).toFun x)
        (Set.Icc (0 : ℝ) T) t :=
    fun x t ht => smoothCcTensor_path_toFun_contDiffWithinAt (I := I) (M := M) g₀ Sfam hSfam x ht
  have hCR : ∀ α : M, ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
      ((kk : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr (I := I) 0 2 α
          (fun z : M => (Sfam p.2).toSection z) p.1)
      ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
    intro α p hp
    have hpbase := hbaseRS α p.1 hp.1
    have hsub : ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) ⊆
        ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := fun q hq => ⟨Set.mem_univ _, hq.2⟩
    have hFwithin : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ((kk : ℕ) : WithTop ℕ∞)
        (fun p : M × ℝ => (⟨p.1, (Sfam p.2).toSection p.1⟩ :
          TotalSpace (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
            (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)))
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) p :=
      (hSfam p (hsub hp)).mono hsub
    have hsource : (⟨p.1, (Sfam p.2).toSection p.1⟩ :
        TotalSpace (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)) ∈
        (trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α).source := by
      rw [Bundle.Trivialization.mem_source]; exact hpbase
    have hrepr := ((Bundle.Trivialization.contMDiffWithinAt_iff
      (IM := I.prod 𝓘(ℝ, ℝ)) (n := ((kk : ℕ) : WithTop ℕ∞))
      (f := fun p : M × ℝ => (⟨p.1, (Sfam p.2).toSection p.1⟩ :
        TotalSpace (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)))
      (s := (chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) (x₀ := p)
      (e := trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α) hsource).mp hFwithin).2
    refine hrepr.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ (hbaseRS α q.1 hq.1)]
    · rw [DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hpbase]
  have hChartCommute : ∀ (α : M) (x : M), x ∈ (chartAt H α).source → ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr (I := I) 0 2 α
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD z t)) x =
        iteratedDerivWithin j
          (fun s => DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr
            (I := I) 0 2 α (fun z : M => (Sfam s).toSection z) x)
          (Set.Icc (0 : ℝ) T) t := by
    intro α x hx t ht
    have hxRSbase := hbaseRS α x hx
    set Φ : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E :=
      ((trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α).continuousLinearMapAt ℝ x).comp
        ((DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 x).symm
          : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)
      with hΦ
    have hΦeq : ∀ s : ℝ, Φ ((Sfam s).toFun x) =
        DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr
          (I := I) 0 2 α (fun z : M => (Sfam s).toSection z) x := by
      intro s
      rw [hΦ, ContinuousLinearMap.comp_apply,
        DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply]
      have hsymm : ((DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 x).symm
          : DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E →L[ℝ] DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)
          ((Sfam s).toFun x) = (Sfam s).toSection x := by
        change (DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 x).symm
            ((DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 x)
              ((Sfam s).toSection x)) = (Sfam s).toSection x
        exact (DifferentialGeometry.Geometry.TensorField.tensorRSSpaceContinuousLinearEquiv
          (I := I) 0 2 x).symm_apply_apply _
      rw [hsymm]
    have hΦLHS : DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr
          (I := I) 0 2 α (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD z t)) x =
        Φ (jetD x t) := by
      rw [DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply, hΦ,
        ContinuousLinearMap.comp_apply]
      rfl
    have hcomm := clm_comm_iteratedDerivWithin_finiteOrder Φ
      (fun s => (Sfam s).toFun x) hT ht j
      ((hfiberSec x t ht).of_le (by exact_mod_cast hj))
    rw [hΦLHS, show jetD x t =
        iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t from rfl,
      ← hcomm]
    exact iteratedDerivWithin_congr (fun s _ => hΦeq s) ht
  have hChartJet : ∀ α : M, ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E) ((0 : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr (I := I) 0 2 α
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD z p.2)) p.1)
      ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) := by
    intro α
    have hCRj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        ((0 + j : ℕ) : WithTop ℕ∞)
        (fun p : M × ℝ =>
          DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr (I := I) 0 2 α
            (fun z : M => (Sfam p.2).toSection z) p.1)
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) :=
      (hCR α).of_le (by exact_mod_cast (by omega : 0 + j ≤ kk))
    have hvecjet := vec_iteratedPartialSnd_set_contMDiffOn_Icc_finiteOrder
      (V := DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E) (U := (chartAt H α).source) hT
      (fun x s => DifferentialGeometry.Geometry.Connection.tensorRSChartESectionRepr
        (I := I) 0 2 α (fun z : M => (Sfam s).toSection z) x) j 0 hCRj
    refine hvecjet.congr ?_
    intro p hp
    exact hChartCommute α p.1 hp.1 p.2 hp.2
  have hJet : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E))
      ((0 : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD p.1 p.2)))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := by
    refine contMDiffOn_of_locally_contMDiffOn ?_
    rintro ⟨x₀, s₀⟩ ⟨-, hs₀⟩
    refine ⟨(chartAt H x₀).source ×ˢ (Set.univ : Set ℝ),
      (chartAt H x₀).open_source.prod isOpen_univ,
      ⟨mem_chart_source H x₀, Set.mem_univ _⟩, ?_⟩
    set α : M := x₀ with hα
    have hsub_eq : ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) ∩
        ((chartAt H x₀).source ×ˢ (Set.univ : Set ℝ)) =
        (chartAt H x₀).source ×ˢ Set.Icc (0 : ℝ) T := by
      ext ⟨y, u⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_true]
      tauto
    rw [hsub_eq]
    intro p₀ hp₀
    obtain ⟨hx₀source, hs₀'⟩ := hp₀
    have hbaseSet : p₀.1 ∈ (trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α).baseSet := hbaseRS α p₀.1 hx₀source
    have hsource : (⟨p₀.1, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD p₀.1 p₀.2)⟩ :
        TotalSpace (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)) ∈
        (trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α).source := by
      rw [Bundle.Trivialization.mem_source]; exact hbaseSet
    have hfib : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E) ((0 : ℕ) : WithTop ℕ∞)
        (fun p : M × ℝ =>
          ((trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
              (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α)
            ⟨p.1, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD p.1 p.2)⟩).2)
        ((chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) p₀ := by
      refine ((hChartJet α) p₀ ⟨hx₀source, hs₀'⟩).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        rw [DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply,
          Bundle.Trivialization.continuousLinearMapAt_apply,
          Bundle.Trivialization.coe_linearMapAt_of_mem _ (hbaseRS α p.1 hp.1)]
      · rw [DifferentialGeometry.Geometry.Connection.tensorRSChartE_section_repr_apply,
          Bundle.Trivialization.continuousLinearMapAt_apply,
          Bundle.Trivialization.coe_linearMapAt_of_mem _ hbaseSet]
    exact ((Bundle.Trivialization.contMDiffWithinAt_iff
      (IM := I.prod 𝓘(ℝ, ℝ)) (n := ((0 : ℕ) : WithTop ℕ∞))
      (f := fun p : M × ℝ => (⟨p.1, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofModel (jetD p.1 p.2)⟩ :
        TotalSpace (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z)))
      (s := (chartAt H α).source ×ˢ Set.Icc (0 : ℝ) T) (x₀ := p₀)
      (e := trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) α) hsource).mpr
      ⟨contMDiffWithinAt_fst, hfib⟩)
  exact tensorRSModel_selfPairing_continuousOn_local (I := I) (M := M) g₀
    (fun p : M × ℝ => jetD p.1 p.2) hJet.continuousOn

set_option backward.isDefEq.respectTransparency false in
theorem smoothCcTensorPath_eigenPairing_timeJet_uniform_bound
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (kk j : ℕ) (hj : j ≤ kk)
    (Sfam : ℝ → SmoothCcTensor g₀ 0 2)
    (hSfam : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E))
      ((kk : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1 ((Sfam p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T)) :
    ∃ C : ℝ, ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      |iteratedDerivWithin j
          (fun s => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
            (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Sfam s)) i)
          (Set.Icc (0 : ℝ) T) t| ≤ C := by
  classical
  have _ : IsFiniteMeasure
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      g₀
  set μ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g₀
    with hμ
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2 with hhc
  have hdiag := smoothCcTensorPath_timeJet_selfPairing_continuousOn (I := I) (M := M)
    g₀ hT kk j hj Sfam hSfam
  obtain ⟨K, hK⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hdiag
  refine ⟨(1 + (K * μ.real Set.univ)) / 2, ?_⟩
  intro i t ht
  have hkinf : ((kk : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hjW : ((j : ℕ) : WithTop ℕ∞) ≤ ((kk : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
  set eig := Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g₀ 0 2 i
    with heig
  have heigM := Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_contMDiff
    (I := I) (M := M) g₀ 0 2 i
  have heigP : ContMDiff (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I z) p.1
        (eig.toSection p.1)) :=
    heigM.comp contMDiff_fst
  have hpairing : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ((kk : ℕ) : WithTop ℕ∞)
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 p.1
          (eig.toFun p.1) ((Sfam p.2).toFun p.1))
      ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) :=
    tensorInnerPointwise_pair_section_jointContMDiffOn (I := I) (M := M) hkinf g₀
      (fun _ : ℝ => eig) Sfam ((heigP.contMDiffOn).of_le hkinf) hSfam
  have hcoeffInt : ∀ S : SmoothCcTensor g₀ 0 2,
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) S) i =
        ∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (eig.toFun x) (S.toFun x) ∂μ := by
    intro S
    rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner,
      Spectral.Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma_apply,
      ← Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g₀ 0 2 i,
      ← SmoothCcTensor.toL2_apply
        (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g₀ 0 2 i),
      SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_def]
    rfl
  have hLHSfun : (fun s : ℝ => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
        (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Sfam s)) i)
      = (fun s : ℝ => ∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
          (I := I) (M := M) g₀ 0 2 x (eig.toFun x) ((Sfam s).toFun x) ∂μ) :=
    funext fun s => hcoeffInt (Sfam s)
  have hinter := iteratedDerivWithin_integral_param_Icc_finiteOrder μ hT j
    (fun x s => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
      (I := I) (M := M) g₀ 0 2 x (eig.toFun x) ((Sfam s).toFun x))
    (hpairing.of_le hjW) t ht
  have hγfam : ∀ x : M, ContDiffWithinAt ℝ ((j : ℕ) : WithTop ℕ∞)
      (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t := fun x =>
    (smoothCcTensor_path_toFun_contDiffWithinAt (I := I) (M := M) g₀ Sfam hSfam x ht).of_le hjW
  have hfib : ∀ x : M,
      iteratedDerivWithin j
          (fun s => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
            (I := I) (M := M) g₀ 0 2 x (eig.toFun x) ((Sfam s).toFun x))
          (Set.Icc (0 : ℝ) T) t
        = DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
            (eig.toFun x)
            (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t) := by
    intro x
    have hL := clm_comm_iteratedDerivWithin_finiteOrder
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerModelContinuousLinearMap
        (I := I) (M := M) g₀ 0 2 x (eig.toFun x))
      (fun s => (Sfam s).toFun x) hT ht j (hγfam x)
    simpa only [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerModelContinuousLinearMap_apply]
      using hL
  have hjet_slice_cont : Continuous (fun x : M =>
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) := by
    have harg : ContinuousOn (fun x : M => ((x, t) : M × ℝ)) (Set.univ : Set M) := by fun_prop
    have hmaps : Set.MapsTo (fun x : M => ((x, t) : M × ℝ)) (Set.univ : Set M)
        ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) T) := fun x _ => ⟨Set.mem_univ _, ht⟩
    have hcomp := hdiag.comp harg hmaps
    rw [continuousOn_univ] at hcomp
    exact hcomp
  have hjet_int : MeasureTheory.Integrable (fun x : M =>
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) μ :=
    integrableOn_univ.mp (hjet_slice_cont.continuousOn.integrableOn_compact isCompact_univ)
  have heig_int : MeasureTheory.Integrable (fun x : M =>
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (eig.toFun x) (eig.toFun x)) μ :=
    SmoothCcTensor.integrable_inner_cross (I := I) (M := M) eig eig
  have hmaj_int : MeasureTheory.Integrable (fun x : M =>
      (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (eig.toFun x) (eig.toFun x) +
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) / 2) μ :=
    (heig_int.add hjet_int).div_const 2
  have hbound_pt : ∀ x : M,
      ‖iteratedDerivWithin j
          (fun s => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
            (I := I) (M := M) g₀ 0 2 x (eig.toFun x) ((Sfam s).toFun x))
          (Set.Icc (0 : ℝ) T) t‖ ≤
        (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
            (eig.toFun x) (eig.toFun x) +
          DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
            (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
            (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) / 2 := by
    intro x
    rw [hfib x, Real.norm_eq_abs]
    exact tensorInnerPointwise_abs_le_half_selfInner_add (I := I) (M := M) g₀ x _ _
  have h1 : ‖∫ x, iteratedDerivWithin j
        (fun s => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
          (I := I) (M := M) g₀ 0 2 x (eig.toFun x) ((Sfam s).toFun x))
        (Set.Icc (0 : ℝ) T) t ∂μ‖ ≤
      ∫ x, (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (eig.toFun x) (eig.toFun x) +
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) / 2 ∂μ :=
    MeasureTheory.norm_integral_le_of_norm_le hmaj_int
      (Filter.Eventually.of_forall hbound_pt)
  have h2 : (∫ x, (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
          (I := I) (M := M) g₀ 0 2 x (eig.toFun x) (eig.toFun x) +
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)) / 2 ∂μ)
      = ((∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
            (I := I) (M := M) g₀ 0 2 x (eig.toFun x) (eig.toFun x) ∂μ) +
          (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
            (I := I) (M := M) g₀ 0 2 x
            (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
            (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t) ∂μ)) / 2 := by
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add heig_int hjet_int]
  have h3 : (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
        (I := I) (M := M) g₀ 0 2 x (eig.toFun x) (eig.toFun x) ∂μ) = 1 :=
    eigenvectorSmooth_selfInner_integral_eq_one (I := I) (M := M) g₀ i
  have h4 : (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
        (I := I) (M := M) g₀ 0 2 x
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
        (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t) ∂μ)
      ≤ K * μ.real Set.univ := by
    have hle : (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
          (I := I) (M := M) g₀ 0 2 x
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t)
          (iteratedDerivWithin j (fun s => (Sfam s).toFun x) (Set.Icc (0 : ℝ) T) t) ∂μ)
        ≤ ∫ _x, K ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const K) ?_
      · exact Filter.Eventually.of_forall (fun x =>
          DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_nonneg
            (I := I) (M := M) g₀ 0 2 x _)
      · refine Filter.Eventually.of_forall (fun x => ?_)
        have hKx := hK (x, t) ⟨Set.mem_univ _, ht⟩
        rw [Real.norm_eq_abs] at hKx
        exact le_trans (le_abs_self _) hKx
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  rw [hLHSfun, hinter]
  rw [Real.norm_eq_abs] at h1
  linarith [h1, h2, h3, h4]

end FiniteOrderReconJetEnergy

end Spectral
end Analysis
end DifferentialGeometry

end
