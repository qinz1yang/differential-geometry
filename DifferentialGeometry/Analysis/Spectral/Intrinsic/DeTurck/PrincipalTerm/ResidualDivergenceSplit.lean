import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.PartitionOfUnityNormComparison
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CometricSlotPairing
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Application
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.EigenBasis
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SelfAdjointDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotInsertSelfAdjointPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.HomFieldActionL2JetBound
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotSwapPairingCalculus
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.HomFieldJetDecomposition
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma termResidual_vecTail_cons {α : Type*} {n : ℕ} (a : α) (w : Fin n → α) :
    Matrix.vecTail (Fin.cons a w) = w := by
  funext j
  simp [Matrix.vecTail, Fin.cons_succ]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma termResidual_toModel_sum {s : ℕ} (b : M) {ι : Type*} (fs : Finset ι)
    (f : ι → Tensor0SSpace s I b) :
    Tensor0SSpace.toModel (∑ i ∈ fs, f i) = ∑ i ∈ fs, Tensor0SSpace.toModel (f i) :=
  map_sum (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) s b) f fs

omit [NeZero (Module.finrank ℝ E)] in
private lemma termResidual_model_slot0_linear {s : ℕ} {ι : Type*} (fs : Finset ι)
    (T : Tensor0SBundle.Tensor0SModel (s + 1) ℝ E) (c : ι → ℝ) (f : ι → E)
    (rest : Fin s → E) :
    T (Fin.cons (∑ j ∈ fs, c j • f j) rest) = ∑ j ∈ fs, c j * T (Fin.cons (f j) rest) := by
  have h : ∀ u : E, T (Fin.cons u rest) =
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) => E) ℝ) T u) rest := by
    intro u
    rw [continuousMultilinearCurryLeftEquiv_apply]
  rw [h, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, ← h]

omit [NeZero (Module.finrank ℝ E)] in
private lemma termResidual_model_slot1_linear {s : ℕ} {ι : Type*} (fs : Finset ι)
    (T : Tensor0SBundle.Tensor0SModel (s + 1 + 1) ℝ E) (a : E) (c : ι → ℝ) (f : ι → E)
    (rest : Fin s → E) :
    T (Fin.cons a (Fin.cons (∑ j ∈ fs, c j • f j) rest)) =
      ∑ j ∈ fs, c j * T (Fin.cons a (Fin.cons (f j) rest)) := by
  have hcur : ∀ w : Fin (s + 1) → E,
      T (Fin.cons a w) =
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1 + 1) => E) ℝ) T a) w := by
    intro w
    rw [continuousMultilinearCurryLeftEquiv_apply]
  rw [hcur,
    termResidual_model_slot0_linear (E := E) fs
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1 + 1) => E) ℝ) T a)
      c f rest]
  exact Finset.sum_congr rfl fun j _ => by rw [hcur]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma termResidual_orthoFrame_expansion (g₀ : SmoothRiemannianMetric I M) (b : M)
    (u : TangentSpace I b) :
    u = ∑ i : Fin (Module.finrank ℝ E),
      g₀.inner b u (smoothOrthoFrame (I := I) g₀ b i b) •
        smoothOrthoFrame (I := I) g₀ b i b := by
  classical
  let e : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g₀ b i b
  have horth : ∀ a c : Fin (Module.finrank ℝ E),
      g₀.inner b (e a) (e c) = if a = c then 1 else 0 :=
    fun a c => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ b a c
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g₀.inner b (e k) (∑ j ∈ fs, c j • e j) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g₀.inner b (e k) (c j • e j) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g₀.inner b (e k)).map_smul (c j), smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E :=
    Fintype.card_fin _
  set bse := basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse : ∀ i, bse i = e i :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard) i
  have hcoeff : ∀ j : Fin (Module.finrank ℝ E),
      g₀.inner b u (e j) = bse.repr u j := by
    intro j
    rw [g₀.symm b u (e j)]
    conv_lhs => rw [← bse.sum_repr u]
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
      rw [(g₀.inner b (e j)).map_smul (bse.repr u i),
        smul_eq_mul, hbse i, horth j i])]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [ite_eq_right (fun h => hij h.symm), mul_zero]
  calc u = ∑ i : Fin (Module.finrank ℝ E), bse.repr u i • bse i := (bse.sum_repr u).symm
    _ = ∑ i : Fin (Module.finrank ℝ E), g₀.inner b u (e i) • e i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i, hbse i]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma termResidual_toModel_contract_covariant (s : ℕ) (b : M) (v : TangentSpace I b)
    (A : TensorRSSpace 0 (s + 1) I b) (D : Tensor0SSpace 0 I b) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from
          Tensor0SBundle.contractCovariant 0 s b v A) D) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (s + 1) I b from A) D)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b v) m) :=
  rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma termResidual_covDivergence_toSection (g₀ : SmoothRiemannianMetric I M)
    (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) (b : M) :
    ((covDivergence (I := I) (M := M) g₀ s V).toSection b : TensorRSSpace 0 s I b) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.contractCovariant 0 s b (smoothOrthoFrame (I := I) g₀ b i b)
          (tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 1) V b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))) := by
  classical
  rw [covDivergence_toSection_apply (I := I) (M := M) g₀ s V b]
  rw [covDivergenceRaw]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let ei : TangentSpace I b := smoothOrthoFrame (I := I) g₀ b i b
  have hSmooth_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
        (smoothOrthoFrame (I := I) g₀ b i z)) b :=
    (smoothOrthoFrame_smooth (I := I) g₀ b i).contMDiffAt.mdifferentiableAt (by simp)
  rw [codiffPsi_apply (I := I) (M := M) g₀ s V b hSmooth_at hSmooth_at]
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 0 (s + 1) V b
    (tangentSpaceModelContinuousLinearEquiv (I := I) b ei),
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma termResidual_toModel_doubleTraceFib (g₀ : SmoothRiemannianMetric I M) (b : M)
    (W : Tensor0SSpace (2 + 2) I b) (m : Fin 2 → E) :
    Tensor0SSpace.toModel (DeTurck.cometricDoubleTraceFib (I := I) g₀ 2 b W) m =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel W
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b)) m)) := by
  classical
  let e : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g₀ b i b
  let ve := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b (e i)
  rw [DeTurck.cometricDoubleTraceFib_eq_orthoFrame_diag (I := I) g₀ 2 b
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) b) W]
  rw [termResidual_toModel_sum (I := I) (M := M) b Finset.univ
    (fun i => Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 b
      (Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (2 + 1) b W
        (e i))
      (e i))]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (2 + 1) b W
      (e i))
    (v0 := e i) (vs := m)]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M) (T := W)
    (v0 := e i)
    (vs := Fin.cons (ve i) m)]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma termResidual_slot01_transpose (g₀ g₁ : SmoothRiemannianMetric I M) (b : M)
    (T : Tensor0SBundle.Tensor0SModel (2 + 1 + 1) ℝ E) (m : Fin 2 → E) :
    (∑ i : Fin (Module.finrank ℝ E),
        T (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ b
                (smoothOrthoFrame (I := I) g₀ b i b))) m))) =
      ∑ i : Fin (Module.finrank ℝ E),
        T (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ b
                (smoothOrthoFrame (I := I) g₀ b i b)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b)) m)) := by
  classical
  let e : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g₀ b i b
  let Λ : TangentSpace I b →L[ℝ] TangentSpace I b :=
    metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ b
  let ve : Fin (Module.finrank ℝ E) → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b (e i)
  have hadj : ∀ a c : TangentSpace I b, g₀.inner b (Λ a) c = g₀.inner b a (Λ c) :=
    fun a c => metricComparisonDifferenceEndomorphism_g0_self_adjoint (I := I) g₀ g₁ b a c
  have hexp : ∀ v : TangentSpace I b,
      v = ∑ j : Fin (Module.finrank ℝ E), g₀.inner b v (e j) • e j :=
    fun v => termResidual_orthoFrame_expansion (I := I) (M := M) g₀ b v
  have hexpM : ∀ v : TangentSpace I b,
      tangentSpaceModelContinuousLinearEquiv (I := I) b v =
        ∑ j : Fin (Module.finrank ℝ E), g₀.inner b v (e j) • ve j := by
    intro v
    calc
      tangentSpaceModelContinuousLinearEquiv (I := I) b v =
          tangentSpaceModelContinuousLinearEquiv (I := I) b
            (∑ j : Fin (Module.finrank ℝ E), g₀.inner b v (e j) • e j) :=
        congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) b) (hexp v)
      _ = ∑ j : Fin (Module.finrank ℝ E), g₀.inner b v (e j) • ve j := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
  have hL : ∀ i : Fin (Module.finrank ℝ E),
      T (Fin.cons (ve i)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Λ (e i))) m)) =
        ∑ j : Fin (Module.finrank ℝ E), g₀.inner b (Λ (e i)) (e j) *
          T (Fin.cons (ve i) (Fin.cons (ve j) m)) := by
    intro i
    conv_lhs => rw [hexpM (Λ (e i))]
    exact termResidual_model_slot1_linear (E := E) Finset.univ T (ve i)
      (fun j => g₀.inner b (Λ (e i)) (e j)) (fun j => ve j) m
  have hR : ∀ i : Fin (Module.finrank ℝ E),
      T (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Λ (e i)))
          (Fin.cons (ve i) m)) =
        ∑ j : Fin (Module.finrank ℝ E), g₀.inner b (Λ (e i)) (e j) *
          T (Fin.cons (ve j) (Fin.cons (ve i) m)) := by
    intro i
    conv_lhs => rw [hexpM (Λ (e i))]
    exact termResidual_model_slot0_linear (E := E) Finset.univ T
      (fun j => g₀.inner b (Λ (e i)) (e j)) (fun j => ve j) (Fin.cons (ve i) m)
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i _ => hR i)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hco : g₀.inner b (Λ (e j)) (e i) = g₀.inner b (Λ (e i)) (e j) := by
    rw [hadj (e j) (e i), g₀.symm b (e j) (Λ (e i))]
  rw [hco]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma termResidual_covGrad_eval (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g₀ 0 s) (b : M) (D : Tensor0SSpace 0 I b)
    (v0 : E) (vs : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (s + 1) I b from
          (covGrad (I := I) (M := M) g₀ 0 s W).toSection b) D) (Fin.cons v0 vs) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from
          tensorCovDerivAt (I := I) (M := M) g₀ 0 s W b v0) D) vs := by
  have h := covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 s W b D (Fin.cons v0 vs)
  have ht : Matrix.vecTail (Fin.cons v0 vs : Fin (s + 1) → TangentSpace I b) = vs := by
    funext j
    rfl
  exact h.trans (congrArg (fun w : Fin s → E =>
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from
        tensorCovDerivAt (I := I) (M := M) g₀ 0 s W b v0) D) w) ht)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma termResidual_contract_term_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (u₀ : SmoothCcTensor g₀ 0 2) (b : M) (D : Tensor0SSpace 0 I b) (m : Fin 2 → E)
    (i : Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
          Tensor0SBundle.contractCovariant 0 2 b (smoothOrthoFrame (I := I) g₀ b i b)
            (tensorCovDerivAt (I := I) (M := M) g₀ 0 (2 + 1)
              (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                (covGrad (I := I) (M := M) g₀ 0 2 u₀)) b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b
                (smoothOrthoFrame (I := I) g₀ b i b)))) D) m =
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (2 + 1) I b from
            (covGrad (I := I) (M := M) g₀ 0 2 u₀).toSection b) D)
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (((endoCovariantDerivative (I := I) (M := M) g₀)
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) b
                  (smoothOrthoFrame (I := I) g₀ b i b))
                (smoothOrthoFrame (I := I) g₀ b i b))) m) +
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace ((2 + 1) + 1) I b from
            (covGrad (I := I) (M := M) g₀ 0 (2 + 1)
              (covGrad (I := I) (M := M) g₀ 0 2 u₀)).toSection b) D)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ b
                (smoothOrthoFrame (I := I) g₀ b i b))) m)) := by
  classical
  set ei : TangentSpace I b := smoothOrthoFrame (I := I) g₀ b i b with hei
  set Du : SmoothCcTensor g₀ 0 (2 + 1) := covGrad (I := I) (M := M) g₀ 0 2 u₀ with hDu
  set Λf := metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ with hΛf
  let vei := tangentSpaceModelContinuousLinearEquiv (I := I) b ei
  let vLam := tangentSpaceModelContinuousLinearEquiv (I := I) b (Λf b ei)
  let vD : Tensor0SSpace (2 + 1) I b :=
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (2 + 1) I b from Du.toSection b) D
  rw [termResidual_toModel_contract_covariant (I := I) (M := M) 2 b ei _ D m]
  have hderiv := tensorCovDerivAt_operatorFieldApplication_eq (I := I) (M := M) g₀ (2 + 1) (2 + 1)
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 Λf) Du b vei
  rw [hderiv]
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Tensor0SSpace.toModel_add, add_apply]
  congr 1
  · rw [tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ 2 Λf b vei,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [slotInsertEndoFib_apply_eval (I := I) (M := M) (2 + 1) 0 b
      ((endoCovariantDerivative (I := I) (M := M) g₀) Λf b ei) vD
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b ei) m)]
    rw [Fin.cons_zero, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply, Fin.update_cons_zero]
  · rw [slotInsertEndoCc_toSection (I := I) (M := M) g₀ 2 Λf b]
    rw [slotInsertEndoFib_apply_eval (I := I) (M := M) (2 + 1) 0 b (Λf b)
      ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (2 + 1) I b from
        tensorCovDerivAt (I := I) (M := M) g₀ 0 (2 + 1) Du b vei) D)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b ei) m)]
    rw [Fin.cons_zero, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply, Fin.update_cons_zero]
    exact (termResidual_covGrad_eval (I := I) (M := M) g₀ (2 + 1) Du b D vei
      (Fin.cons vLam m)).symm

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma termResidual_term_toModel_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (u₀ : SmoothCcTensor g₀ 0 2) (b : M) (D : Tensor0SSpace 0 I b) (m : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
          (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ u₀).toSection b) D) m =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace ((2 + 1) + 1) I b from
            (covGrad (I := I) (M := M) g₀ 0 (2 + 1)
              (covGrad (I := I) (M := M) g₀ 0 2 u₀)).toSection b) D)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ b
                (smoothOrthoFrame (I := I) g₀ b i b)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b)) m)) := by
  classical
  let Λf := metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁
  let Iu := iteratedCovGrad (I := I) g₀ 0 2 2 u₀
  let IuD : Tensor0SSpace 4 I b :=
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 4 I b from Iu.toSection b) D
  let L := operatorFieldApply (I := I) (M := M) g₀ 4 2
    (DifferentialGeometry.Analysis.Spectral.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
      (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
      (DifferentialGeometry.Geometry.Connection.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
        Λf))
    Iu
  let LD : Tensor0SSpace 2 I b :=
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from L.toSection b) D
  rw [deTurckPrincipalCometricTerm,
    deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo (I := I) (M := M) g₀ g₁]
  rw [show Tensor0SSpace.toModel LD m =
    Tensor0SSpace.toModel
      (DeTurck.cometricDoubleTraceFib (I := I) g₀ 2 b
        (slotInsertEndoFib (I := I) (M := M) (3 + 1) 0 b (Λf b) IuD)) m from rfl]
  rw [termResidual_toModel_doubleTraceFib (I := I) (M := M) g₀ b
    (slotInsertEndoFib (I := I) (M := M) (3 + 1) 0 b (Λf b) IuD) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : TangentSpace I b := smoothOrthoFrame (I := I) g₀ b i b
  rw [slotInsertEndoFib_apply_eval (I := I) (M := M) (3 + 1) 0 b (Λf b) IuD
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m))]
  rw [Fin.cons_zero, tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply, Fin.update_cons_zero]
  rfl

omit [SigmaCompactSpace M] in
private lemma termResidual_gTerm_toModel_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (u₀ : SmoothCcTensor g₀ 0 2) (b : M) (D : Tensor0SSpace 0 I b) (m : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
          (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0)
            (ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
              (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
              (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))))
            (covGrad (I := I) (M := M) g₀ 0 2 u₀)).toSection b) D) m =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (2 + 1) I b from
            (covGrad (I := I) (M := M) g₀ 0 2 u₀).toSection b) D)
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (((endoCovariantDerivative (I := I) (M := M) g₀)
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) b
                  (smoothOrthoFrame (I := I) g₀ b i b))
                (smoothOrthoFrame (I := I) g₀ b i b))) m) := by
  classical
  let Du := covGrad (I := I) (M := M) g₀ 0 2 u₀
  let Λf := metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁
  let Wc := covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
    (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 Λf)
  let L2 := operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0)
    (ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
      (DeTurck.cometricDoubleTraceField (I := I) g₀ 2) Wc)
    Du
  let DuD : Tensor0SSpace (2 + 1) I b :=
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace (2 + 1) I b from Du.toSection b) D
  let WcD : Tensor0SSpace ((2 + 1) + 1) I b :=
    (show Tensor0SSpace (2 + 1) I b →L[ℝ] Tensor0SSpace ((2 + 1) + 1) I b from Wc.toSection b) DuD
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from L2.toSection b) D) m =
    Tensor0SSpace.toModel
      (DeTurck.cometricDoubleTraceFib (I := I) g₀ 2 b WcD) m from rfl]
  rw [termResidual_toModel_doubleTraceFib (I := I) (M := M) g₀ b WcD m]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : TangentSpace I b := smoothOrthoFrame (I := I) g₀ b i b
  have hstep : Tensor0SSpace.toModel WcD
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m)) =
      Tensor0SSpace.toModel
        (slotInsertEndoFib (I := I) (M := M) (2 + 1) 0 b
          ((endoCovariantDerivative (I := I) (M := M) g₀) Λf b e) DuD)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m) := by
    have h := covGrad_slotInsertEndoCc_toSection_eq (I := I) (M := M) g₀ 2 Λf b DuD
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m))
    have ht : Matrix.vecTail (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m) :
        Fin (2 + 1 + 1) → E) =
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m :
          Fin (2 + 1) → E) := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · rfl
      · rfl
    exact h.trans (congrArg (fun w : Fin (2 + 1) → E =>
      Tensor0SSpace.toModel
        (slotInsertEndoFib (I := I) (M := M) (2 + 1) 0 b
          ((endoCovariantDerivative (I := I) (M := M) g₀) Λf b e) DuD) w) ht)
  rw [hstep]
  have happ : Tensor0SSpace.toModel
      (slotInsertEndoFib (I := I) (M := M) (2 + 1) 0 b
        ((endoCovariantDerivative (I := I) (M := M) g₀) Λf b e) DuD)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m) =
      Tensor0SSpace.toModel DuD
          (Function.update
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m) 0
            (tangentLinearMapToModel
              ((endoCovariantDerivative (I := I) (M := M) g₀) Λf b e)
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m :
                Fin (2 + 1) → E) 0))) :=
    slotInsertEndoFib_apply_eval (I := I) (M := M) (2 + 1) 0 b _ _ _
  rw [happ]
  rw [show ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b e) m :
      Fin (2 + 1) → E) 0) =
      tangentSpaceModelContinuousLinearEquiv (I := I) b e from rfl]
  rw [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply,
    Fin.update_cons_zero]

omit [SigmaCompactSpace M] in
theorem termResidual_covDivergence_split (g₀ g₁ : SmoothRiemannianMetric I M)
    (u₀ : SmoothCcTensor g₀ 0 2) :
    covDivergence (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 1)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
          (covGrad (I := I) (M := M) g₀ 0 2 u₀)) =
      deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ u₀ +
        operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0)
          (ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
            (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
            (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))))
          (covGrad (I := I) (M := M) g₀ 0 2 u₀) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro b
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext fun m => ?_
  beta_reduce
  set P : SmoothCcTensor g₀ 0 (2 + 1) :=
    operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 1)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
      (covGrad (I := I) (M := M) g₀ 0 2 u₀) with hP
  set Garm : SmoothCcTensor g₀ 0 (2 + 0) :=
    operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 0)
      (ccOperatorFieldComp (I := I) (M := M) g₀ (2 + 1) ((2 + 1) + 1) (2 + 0)
        (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
        (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ 2
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))))
      (covGrad (I := I) (M := M) g₀ 0 2 u₀) with hGarm
  let A := deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ u₀
  let Asec : TensorRSSpace 0 2 I b :=
    (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ u₀).toSection b
  let e : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun i => smoothOrthoFrame (I := I) g₀ b i b
  let ve : Fin (Module.finrank ℝ E) → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b (e i)
  let Ssum : TensorRSSpace 0 2 I b :=
    ∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.contractCovariant 0 2 b (e i)
        (tensorCovDerivAt (I := I) (M := M) g₀ 0 (2 + 1) P b (ve i))
  let Du := covGrad (I := I) (M := M) g₀ 0 2 u₀
  let WuD : Tensor0SSpace ((2 + 1) + 1) I b :=
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace ((2 + 1) + 1) I b from
      (covGrad (I := I) (M := M) g₀ 0 (2 + 1) Du).toSection b) D
  rw [show ((A + Garm).toSection b : TensorRSSpace 0 2 I b) =
    Asec + (Garm.toSection b : TensorRSSpace 0 2 I b) from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [show (((Asec + (Garm.toSection b : TensorRSSpace 0 2 I b)) : TensorRSSpace 0 2 I b)) D =
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
      (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ u₀).toSection b) D +
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from Garm.toSection b) D from rfl]
  rw [Tensor0SSpace.toModel_add, add_apply]
  rw [termResidual_covDivergence_toSection (I := I) (M := M) g₀ 2 P b]
  rw [show (Ssum : TensorRSSpace 0 2 I b) D =
    ∑ i : Fin (Module.finrank ℝ E),
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
        Tensor0SBundle.contractCovariant 0 2 b (smoothOrthoFrame (I := I) g₀ b i b)
          (tensorCovDerivAt (I := I) (M := M) g₀ 0 (2 + 1) P b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (smoothOrthoFrame (I := I) g₀ b i b)))) D from by
    exact sum_apply _ _ _]
  rw [termResidual_toModel_sum (I := I) (M := M) b Finset.univ
    (fun i => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from
      Tensor0SBundle.contractCovariant 0 2 b (smoothOrthoFrame (I := I) g₀ b i b)
        (tensorCovDerivAt (I := I) (M := M) g₀ 0 (2 + 1) P b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (smoothOrthoFrame (I := I) g₀ b i b)))) D)]
  rw [sum_apply]
  rw [hP]
  rw [Finset.sum_congr rfl (fun i _ =>
    termResidual_contract_term_eq (I := I) (M := M) g₀ g₁ u₀ b D m i)]
  rw [Finset.sum_add_distrib]
  rw [termResidual_term_toModel_eq (I := I) (M := M) g₀ g₁ u₀ b D m]
  rw [hGarm]
  rw [termResidual_gTerm_toModel_eq (I := I) (M := M) g₀ g₁ u₀ b D m]
  rw [termResidual_slot01_transpose (I := I) (M := M) g₀ g₁ b
    (Tensor0SSpace.toModel WuD) m]
  exact add_comm _ _

end Spectral
end Analysis
end DifferentialGeometry

end
