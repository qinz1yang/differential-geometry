module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.L2Bound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.LaplacianDifferenceCore
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeDependentApplication
public import DifferentialGeometry.Analysis.Elliptic.LaplacianDifference.Continuity

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem lapDiffHs_apply_eq_lapDiff
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) {tau : ℝ}
    (hcore : ∀ s ∈ Set.Icc (0 : ℝ) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : ℝ)),
        Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : ℝ)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) v) :
    ∀ s ∈ Set.Icc (0 : ℝ) tau,
      ∀ u : Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0 2,
        Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) = 0)
            (Elliptic.LaplacianDifference.lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) 0
              (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
                (g := g_fam (T : ℝ)) (r := 0) (s := 0)
                (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u)) =
          lapDiff (I := I) (M := M) g_fam T s u := by
  classical
  intro s hs u
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let h : SmoothRiemannianMetric I M := g_fam ((T : ℝ) - s)
  let J : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 2 →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 (((0 : ℕ) : ℝ) + 2) :=
    (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2)).toContinuousLinearEquiv.toContinuousLinearMap
  let K : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 ((0 : ℕ) : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) = 0)).toContinuousLinearEquiv.toContinuousLinearMap
  let L := K.comp ((Elliptic.LaplacianDifference.lapDiffHs (I := I) (M := M) q h 0).comp J)
  let R := lapDiff (I := I) (M := M) g_fam T s
  change L u = R u
  have hdense : DenseRange
      (ScalarH2Core (I := I) (M := M) q).subtype :=
    (Tensor.SobolevScale.Embedding.tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 2)).denseRange_val
  have heq :
      L ∘ (ScalarH2Core (I := I) (M := M) q).subtype =
        R ∘ (ScalarH2Core (I := I) (M := M) q).subtype := by
    funext v
    let U : SmoothCcTensor q 0 0 :=
      tensorHsSmoothRepr (I := I) (M := M) v.1 v.2
    have hrepr :
        Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 2 U = v.1 := by
      simpa only [U, ccToHsLin_apply] using
        (ccToHsLin_repr (I := I) (M := M) q 0
          (show (0 : ℝ) ≤ 2 by norm_num) v.1 v.2)
    change L v.1 = R v.1
    rw [← hrepr]
    have hJ :
        J (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 2 U) =
          Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (((0 : ℕ) : ℝ) + 2) U := by
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      rfl
    rw [show L (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 2 U) =
        Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 0
          (scalarLapDiffCc (I := I) q h U) by
      change K (Elliptic.LaplacianDifference.lapDiffHs (I := I) (M := M) q h 0
          (J (Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 2 U))) = _
      rw [hJ, Elliptic.LaplacianDifference.lapDiffHs_apply_ccTensorToHs (I := I) (M := M)]
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      rfl]
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    rw [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    have hc := congrArg
      (fun Z : Integration.L2.Hilbert.TensorL2 0 0 q =>
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0) Z i)
      (hcore s hs v)
    simp only [Tensor.SobolevScale.tensorHsZeroEquivL2_tensorL2Coeff] at hc
    rw [lapDiffCore_eq_cc (I := I) (M := M)] at hc
    simpa only [R, q, h, U, hrepr] using hc.symm
  have hfun := hdense.equalizer L.continuous R.continuous heq
  exact congr_fun hfun u

theorem lapHs_dyn_on
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular)
    (m k : ℕ)
    (U : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0
      ((m : ℝ) + 2))
    (hU : ContDiffOn ℝ k U (Set.Ioo (0 : ℝ) tau)) :
    ContDiffOn ℝ k
      (fun s => Elliptic.LaplacianDifference.lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
        (g_fam ((T : ℝ) - s)) m (U s))
      (Set.Ioo (0 : ℝ) tau) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let V₂ : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 (0 + 2) (m : ℝ) :=
    fun s => D₂ (U s)
  let V₁ : ℝ → Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 (0 + 1) (m : ℝ) :=
    fun s => D₁ (U s)
  have hV₂ : ContDiffOn ℝ k V₂ (Set.Ioo (0 : ℝ) tau) := by
    have hc := D₂.contDiff.comp_contDiffOn hU
    have hfun : D₂ ∘ U = V₂ := by
      funext s
      rfl
    rw [hfun] at hc
    exact hc
  have hV₁ : ContDiffOn ℝ k V₁ (Set.Ioo (0 : ℝ) tau) := by
    have hc := D₁.contDiff.comp_contDiffOn hU
    have hfun : D₁ ∘ U = V₁ := by
      funext s
      rfl
    rw [hfun] at hc
    exact hc
  have hback : Set.Ioo (0 : ℝ) tau ⊆
      {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s ⟨hs.1.le, hs.2.le⟩
  have h₂ := appHs_dyn_fin (I := I) (M := M) q 2 0 m k
    (fun s => scalarTraceCoeff (I := I) q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (scalarTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback) V₂ hV₂
  have h₁ := appHs_dyn_fin (I := I) (M := M) q 1 0 m k
    (fun s => connTraceCoeff (I := I) q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (connTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback) V₁ hV₁
  refine (h₂.sub h₁).congr ?_
  intro s _hs
  rw [Elliptic.LaplacianDifference.lapHs_eq (I := I) (M := M)]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
