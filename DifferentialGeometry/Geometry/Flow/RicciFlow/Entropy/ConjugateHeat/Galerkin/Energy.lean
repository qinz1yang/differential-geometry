module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.Energy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Critical.Tame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Basic

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.RicciFlow.Entropy


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem galerkinVec_norm_sq
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real) (sigma : Real) :
    ‖scalarGalerkinVec (I := I) (M := M) q F c sigma‖ ^ 2 =
      ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i sigma * (c i) ^ 2 := by
  classical
  rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum]
  rw [tsum_eq_sum (s := F) (fun i hi => by
    rw [scalarGalerkinVec_coeff, ite_eq_right hi]
    ring)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [scalarGalerkinVec_coeff, ite_eq_left hi]

omit [BoundarylessManifold I M] in
open scoped Classical in
omit [NeZero (Module.finrank ℝ E)] in
private theorem galerkin_crit_nf
    (q : SmoothRiemannianMetric I M)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (c f R : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (k : Nat) (C : Real)
    (hforce : ∀ i, f i = R i)
    (hcrit :
      2 * ∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i * R i) ≤
        ((23 : Real) / 12) *
            (∑ i ∈ F,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((k + 1 : Nat) : Real) *
                ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i) ^ 2) +
          C * ∑ i ∈ F,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
              ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i) ^ 2) :
      2 * ∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) * (c i * f i) ≤
        ((23 : Real) / 12) *
            (∑ i ∈ F,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((k : Real) + 1) * (c i) ^ 2) +
          C * ∑ i ∈ F,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) * (c i) ^ 2 := by
  have hleft :
      (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i * R i)) =
        ∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) * (c i * f i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [scalarGalerkinVec_coeff, ite_eq_left hi, hforce i]
  have hhigh :
      (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((k + 1 : Nat) : Real) *
            ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i) ^ 2) =
        ∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((k : Real) + 1) * (c i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_add, Nat.cast_one, scalarGalerkinVec_coeff, ite_eq_left hi]
  have hlow :
      (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            ((scalarGalerkinVec (I := I) (M := M) q F c 0).coeff i) ^ 2) =
        ∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) * (c i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [scalarGalerkinVec_coeff, ite_eq_left hi]
  rw [hleft, hhigh, hlow] at hcrit
  exact hcrit

private def GalerkinCriticalBound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (tau : Real) (Cmid : Nat → Real) : Prop :=
  let q := S.metric (T : Real)
  ∀ (n : Nat) s, s ∈ Set.Icc (0 : Real) tau →
    ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
      (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0)
      (hv : (Function.support v.coeff).Finite),
      hv.toFinset ⊆ F →
        2 * ∑ i ∈ F,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : Real) *
              (v.coeff i *
                Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) q 0 0)
                  (SmoothCcTensor.toL2
                    (scalarLapDiffCc (I := I) q
                        (S.metric ((T : Real) - s))
                        (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
                          (I := I) (M := M) v hv) +
                      DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
                        (I := I) (M := M) q 0 0
                        (conjCoeff (I := I) (M := M) S ((T : Real) - s))
                        (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
                          (I := I) (M := M) v hv))) i) ≤
          ((23 : Real) / 12) *
              (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                  ((n + 1 : Nat) : Real) * (v.coeff i) ^ 2) +
            Cmid n *
              (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                  (v.coeff i) ^ 2)

private def GalerkinCoreCompatibility
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) (tau : Real) : Prop :=
  let q := S.metric (T : Real)
  ∀ s ∈ Set.Icc (0 : Real) tau,
    ∀ v : ScalarH2Core (I := I) (M := M) q,
      Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0)
          (lapDiff (I := I) (M := M) S.metric T s v.1) =
        lapDiffCore (I := I) (M := M) q
          (S.metric ((T : Real) - s)) v

open scoped Classical in
private theorem galerkin_closure
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real}
    (Cmid : Nat → Real) (hcrit : GalerkinCriticalBound (I := I) (M := M) S T tau Cmid)
    (hcore : GalerkinCoreCompatibility (I := I) (M := M) S T tau)
    (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0))
    (V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M)
      (S.metric (T : Real)) 0 0 → Real) :
    ∀ (N k : Nat), ∀ t ∈ Set.Ico (0 : Real) tau,
      2 * ∑ i ∈ Fs N,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            (V N t i *
              (scalarGalerkinPert (I := I) (M := M) S T t
                (scalarGalerkinVec (I := I) (M := M)
                  (S.metric (T : Real)) (Fs N) (V N t) 2)).coeff i) ≤
        ((23 : Real) / 12) *
            galerkinEnergy (I := I) (M := M) (Fs N) (V N)
              ((k : Real) + 1) t +
          Cmid k * galerkinEnergy (I := I) (M := M) (Fs N) (V N)
            (k : Real) t := by
  classical
  intro N k t ht
  let q : SmoothRiemannianMetric I M := S.metric (T : Real)
  let v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 0
  let hv : (Function.support v.coeff).Finite :=
    scalarGalerkinVec_finite (I := I) (M := M) q (Fs N) (V N t) 0
  have hsub : hv.toFinset ⊆ Fs N := by
    intro i hi
    exact scalarGalerkinVec_support (I := I) (M := M) q (Fs N) (V N t) 0
      (hv.mem_toFinset.mp hi)
  have hcrit' := hcrit k t (Set.Ico_subset_Icc_self ht) (Fs N) v hv hsub
  let R : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real := fun i =>
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
      (SmoothCcTensor.toL2
        (scalarLapDiffCc (I := I) q (S.metric ((T : Real) - t))
            (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
              (I := I) (M := M) v hv) +
          DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
            (I := I) (M := M) q 0 0
            (conjCoeff (I := I) (M := M) S ((T : Real) - t))
            (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
              (I := I) (M := M) v hv))) i
  have hforce (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0) :
      (scalarGalerkinPert (I := I) (M := M) S T t
        (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i = R i := by
    exact galerkinPert_fin_of (I := I) (M := M) S T t
        (hcore t (Set.Ico_subset_Icc_self ht)) (Fs N) (V N t) i
  have hcritR :
      2 * ∑ i ∈ Fs N,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            (v.coeff i * R i) ≤
        ((23 : Real) / 12) *
            (∑ i ∈ Fs N,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                ((k + 1 : Nat) : Real) * (v.coeff i) ^ 2) +
          Cmid k * ∑ i ∈ Fs N,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
              (v.coeff i) ^ 2 := by
    exact hcrit'
  have hnf := galerkin_crit_nf (I := I) (M := M) q (Fs N)
    (V N t)
    (fun i =>
      (scalarGalerkinPert (I := I) (M := M) S T t
        (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
    R k (Cmid k) hforce hcritR
  exact hnf

open scoped Classical in
omit [BoundarylessManifold I M] in
private theorem galerkin_initial_energy_bound
    (q : SmoothRiemannianMetric I M) (u0 : SmoothCcTensor q 0 0)
    (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
    (V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (hinit : ∀ N i, i ∈ Fs N →
      V N 0 i = Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
        (SmoothCcTensor.toL2 u0) i) :
    ∀ (N k : Nat),
      galerkinEnergy (I := I) (M := M) (Fs N) (V N) (k : Real) 0 ≤
        ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (k : Real) u0‖ ^ 2 := by
  intro N k
  rw [galerkinEnergy]
  calc
    ∑ i ∈ Fs N, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
          (V N 0 i) ^ 2 =
        ∑ i ∈ Fs N,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (k : Real) *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
              (SmoothCcTensor.toL2 u0) i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hinit N i hi]
    _ ≤ ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (k : Real) u0‖ ^ 2 :=
      Analysis.Sobolev.TensorHilbert.CovariantJet.cc_partial_le_norm (I := I) (M := M) q 0 (k : Real) u0 (Fs N)

open scoped Classical in
theorem galerkin_bound_on
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : D.RegularTime) {tau : Real}
    (hG : IsConjGalerkinTime (I := I) (M := M) S T ⟨tau⟩) :
    let q := S.metric (T : Real)
    ∀ (Cmid : Nat → Real), (∀ n, 0 ≤ Cmid n) →
      (∀ (n : Nat) s, s ∈ Set.Icc (0 : Real) tau →
        ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0))
          (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0)
          (hv : (Function.support v.coeff).Finite),
          hv.toFinset ⊆ F →
            2 * ∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                  (v.coeff i *
                    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                      (tensorResolventL2_isCompactOperator
                        (I := I) (M := M) q 0 0)
                      (SmoothCcTensor.toL2
                        (scalarLapDiffCc (I := I) q
                            (S.metric ((T : Real) - s))
                            (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
                              (I := I) (M := M) v hv) +
                          DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.scalarSmul
                            (I := I) (M := M) q 0 0
                            (conjCoeff (I := I) (M := M) S
                              ((T : Real) - s))
                            (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
                              (I := I) (M := M) v hv))) i) ≤
              ((23 : Real) / 12) *
                  (∑ i ∈ F,
                    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                      ((n + 1 : Nat) : Real) * (v.coeff i) ^ 2) +
                Cmid n *
                  (∑ i ∈ F,
                    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                      (v.coeff i) ^ 2)) →
      (∀ s ∈ Set.Icc (0 : Real) tau,
        ∀ v : ScalarH2Core (I := I) (M := M) q,
          Tensor.SobolevScale.tensorHsZeroEquivL2 (I := I) (M := M)
              (tensorResolventL2_isCompactOperator
                (I := I) (M := M) q 0 0)
              (lapDiff (I := I) (M := M) S.metric T s v.1) =
            lapDiffCore (I := I) (M := M) q
              (S.metric ((T : Real) - s)) v) →
      ∀ (u0 : SmoothCcTensor q 0 0)
        (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)),
        ∃ V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          (∀ N i, i ∈ Fs N →
            ContinuousOn (fun t => V N t i) (Set.Icc (0 : Real) tau)) ∧
          (∀ N t, t ∈ Set.Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
            HasDerivWithinAt (fun r => V N r i)
              (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
                (scalarGalerkinPert (I := I) (M := M) S T t
                  (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
              (Set.Ici t) t) ∧
          (∀ N i, i ∈ Fs N →
            V N 0 i =
              Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2 u0) i) ∧
          (∀ N t i, i ∉ Fs N → V N t i = 0) ∧
          ∀ k : Nat, ∃ Bound : Real, ∀ N t,
            t ∈ Set.Icc (0 : Real) tau →
              galerkinEnergy (I := I) (M := M) (Fs N) (V N)
                (k : Real) t ≤ Bound := by
  classical
  intro q Cmid hCmid hcrit hcore u0 Fs
  let uInitial : Tensor.SobolevScale.TensorHs (I := I) (M := M) q 0 0 0 :=
    Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 0 u0
  obtain ⟨V, hV⟩ := Classical.axiomOfChoice (fun N => hG.exists_solution uInitial (Fs N))
  let Fseq : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    fun N t i =>
      (scalarGalerkinPert (I := I) (M := M) S T t
        (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i
  have hcont : ∀ N i, i ∈ Fs N →
      ContinuousOn (fun t => V N t i) (Set.Icc (0 : Real) tau) := by
    intro N i hi
    exact (hV N).cont i hi
  have hderiv : ∀ N t, t ∈ Set.Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
      HasDerivWithinAt (fun r => V N r i)
        (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i + Fseq N t i)
        (Set.Ici t) t := by
    intro N t ht i hi
    exact (hV N).deriv t ht i hi
  have hinit : ∀ N i, i ∈ Fs N →
      V N 0 i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
          (SmoothCcTensor.toL2 u0) i := by
    intro N i hi
    simpa only [uInitial, Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff] using (hV N).initial i hi
  have hsupp : ∀ N t i, i ∉ Fs N → V N t i = 0 := by
    intro N t i hi
    exact (hV N).support t i hi
  change GalerkinCriticalBound (I := I) (M := M) S T tau Cmid at hcrit
  change GalerkinCoreCompatibility (I := I) (M := M) S T tau at hcore
  have hbounds := galerkin_energy_uniform_bound_perScale
    (I := I) (M := M) (g := q) (r := 0) (s₀ := 0)
    (U := V) (Fseq := Fseq) (sseq := Fs) (T := tau) (σ₀ := 0)
    (Cδ := (23 : Real) / 12) (Cmid := Cmid) (seed := fun _ => 0)
    (B0 := fun k =>
      ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (k : Real) u0‖ ^ 2)
    (by norm_num) hCmid hcont hderiv (by
      intro N k t ht
      simpa only [zero_add, zero_mul, add_zero] using
        galerkin_closure (I := I) (M := M) S T Cmid hcrit hcore Fs V N k t ht)
    (by
      intro N k
      simpa only [zero_add] using
        galerkin_initial_energy_bound (I := I) (M := M) q u0 Fs V hinit N k)
  refine ⟨V, hcont, hderiv, hinit, hsupp, ?_⟩
  simpa only [zero_add] using hbounds

open scoped Classical in
theorem scalar_galerkin_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime) :
    let q := S.metric (T : Real)
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∀ (u0 : SmoothCcTensor q 0 0)
        (Fs : Nat → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0)),
        ∃ V : Nat → Real → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          (∀ N i, i ∈ Fs N →
            ContinuousOn (fun t => V N t i) (Set.Icc (0 : Real) tau)) ∧
          (∀ N t, t ∈ Set.Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
            HasDerivWithinAt (fun r => V N r i)
              (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
                (scalarGalerkinPert (I := I) (M := M) S T t
                  (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
              (Set.Ici t) t) ∧
          (∀ N i, i ∈ Fs N →
            V N 0 i =
              Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2 u0) i) ∧
          (∀ N t i, i ∉ Fs N → V N t i = 0) ∧
          ∀ k : Nat, ∃ Bound : Real, ∀ N t,
            t ∈ Set.Icc (0 : Real) tau →
              galerkinEnergy (I := I) (M := M) (Fs N) (V N)
                (k : Real) t ≤ Bound := by
  classical
  dsimp only
  obtain ⟨G, hG⟩ := exists_scalar_galerkin_solution (I := I) (M := M) S hS T
  let tauG : Real := G.tau
  have htauG : 0 < tauG := by simpa only [tauG] using hG.pos
  obtain ⟨tauC, htauC, _htauC_one, Cmid, hCmid, hcrit⟩ :=
    scalar_crit_tame (I := I) (M := M) S hS T
  have hcore := eventually_lapDiff_apply_scalarH2Core (I := I) (M := M) S.metric hS.smoothMetric T
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hcore
  let tau : Real := min (min tauG tauC) (delta / 2)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact lt_min (lt_min htauG htauC) (half_pos hdelta)
  have htau_tauG : tau ≤ tauG :=
    (min_le_left (min tauG tauC) (delta / 2)).trans (min_le_left tauG tauC)
  have htau_tauC : tau ≤ tauC :=
    (min_le_left (min tauG tauC) (delta / 2)).trans (min_le_right tauG tauC)
  have htau_one : tau ≤ 1 := htau_tauG.trans (by
    simpa only [tauG] using hG.le_one)
  have htau_delta : tau < delta :=
    (min_le_right (min tauG tauC) (delta / 2)).trans_lt (half_lt_self hdelta)
  have hIccC : Set.Icc (0 : Real) tau ⊆ Set.Icc (0 : Real) tauC :=
    fun _ ht => ⟨ht.1, ht.2.trans htau_tauC⟩
  have htball (t : Real) (ht : t ∈ Set.Icc (0 : Real) tau) :
      t ∈ Metric.ball (0 : Real) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt htau_delta
  have hGtau : IsConjGalerkinTime (I := I) (M := M) S T ⟨tau⟩ :=
    galerkin_time_mono (I := I) (M := M) hG htau htau_tauG
  refine ⟨tau, htau, htau_one, ?_⟩
  exact galerkin_bound_on (I := I) (M := M) S T hGtau Cmid hCmid
    (fun n s hs => hcrit n s (hIccC hs))
    (fun s hs => hball (htball s hs))

end DifferentialGeometry.RicciFlow.Entropy

end
