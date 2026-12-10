module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativesJet
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Analysis.TimeInterval
import all Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

private def mixedTimeCurvEquiv : (m : ℕ) → Fin (4 + m) ≃ Fin (m + 4)
  | 0 => Equiv.refl _
  | (m + 1) => DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.frontExtendEquiv (mixedTimeCurvEquiv m)

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem mixedTime_curv_apply_iterCov (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) :
    ∀ (m : ℕ) (x : M) (v : Fin (m + 4) → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m x v =
        (ContinuousMultilinearMap.domDomCongr (mixedTimeCurvEquiv m)
          ((iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04
              (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g) m) x)) v := by
  intro m
  induction m with
  | zero =>
      intro x v
      rfl
  | succ m ih =>
      intro x v
      have hfield :
          CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m =
            MultilinearSection.domDomCongr
              (𝕜 := ℝ) (F := ThreeSpace) (IB := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E := TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (∞ : WithTop ℕ∞) (mixedTimeCurvEquiv m)
              (iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g 4
                (DifferentialGeometry.Geometry.Curvature.metricRm04
                  (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g) m) := by
        refine DFunLike.ext _ _ (fun y => ?_)
        refine ContinuousMultilinearMap.ext (fun w => ?_)
        exact ih y w
      calc
        CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g (m + 1) x v =
            CurvatureOperator.Derivatives.curvCovDerivStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g m
              (CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m) x v :=
          congrArg (fun A => A x v)
            (CurvatureOperator.Derivatives.curvCovDeriv_succ (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m)
        _ = covStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (m + 4)
              (CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m) x v :=
          congrArg (fun A => A x v)
            (CurvatureOperator.Derivatives.curvStep_eq_covStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g m _)
        _ = covStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (m + 4)
              (MultilinearSection.domDomCongr
                (𝕜 := ℝ) (F := ThreeSpace) (IB := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E := TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
                (∞ : WithTop ℕ∞) (mixedTimeCurvEquiv m)
                (iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g 4
                  (DifferentialGeometry.Geometry.Curvature.metricRm04
                    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g) m)) x v :=
          congrArg (fun A => covStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (m + 4) A x v) hfield
        _ = (MultilinearSection.domDomCongr
              (𝕜 := ℝ) (F := ThreeSpace) (IB := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E := TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (∞ : WithTop ℕ∞) (DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.frontExtendEquiv (mixedTimeCurvEquiv m))
              (covStep (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (4 + m)
                (iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g 4
                  (DifferentialGeometry.Geometry.Curvature.metricRm04
                    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g) m))) x v :=
          congrArg (fun A => A x v)
            (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covStep_domDomCongr (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (mixedTimeCurvEquiv m) _)
        _ = (ContinuousMultilinearMap.domDomCongr (mixedTimeCurvEquiv (m + 1))
              ((iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g 4
                (DifferentialGeometry.Geometry.Curvature.metricRm04
                  (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g) (m + 1)) x)) v := by
          rfl

private theorem mixedTime_sum_update_equiv {V : Type u} {n m : ℕ}
    (e : Fin n ≃ Fin m) (F : (Fin n → V) → ℝ) (G : (Fin m → V) → ℝ)
    (R Q : V → V) (hG : ∀ w, G w = F (w ∘ e)) (hR : ∀ w, R w = Q w)
    (v : Fin m → V) :
    (∑ j : Fin m, G (Function.update v j (R (v j)))) =
      ∑ i : Fin n, F (Function.update (v ∘ e) i (Q ((v ∘ e) i))) := by
  classical
  refine (Fintype.sum_equiv e
    (fun i => F (Function.update (v ∘ e) i (Q ((v ∘ e) i))))
    (fun j => G (Function.update v j (R (v j)))) ?_).symm
  intro i
  have hslots : Function.update v (e i) (R (v (e i))) ∘ e =
      Function.update (v ∘ e) i (Q ((v ∘ e) i)) := by
    rw [hR, Function.update_comp_equiv v e (e i) _, Equiv.symm_apply_apply]
    rfl
  exact ((hG (Function.update v (e i) (R (v (e i))))).trans
    (congrArg F hslots)).symm

omit [SigmaCompactSpace M] in
theorem exists_slotEquiv_mixedCurvatureJet_value_of_uniqueDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (J : MixedCurvatureJet S D) (a : ℕ) (x : M) {t' t : ℝ}
    (hdiff : ∀ q : ℕ, ∀ s ∈ D.carrier ∩ Set.Ioc t' t, DifferentiableWithinAt ℝ
      (fun u : ℝ => Evolution.Curvature.mixedCurvatureTensor S D a q u x) D.carrier s)
    (hcar : ∀ s ∈ D.carrier ∩ Set.Ioc t' t, UniqueDiffWithinAt ℝ D.carrier s)
    (hint : ∀ s ∈ D.carrier ∩ Set.Ioc t' t,
      UniqueDiffWithinAt ℝ (D.carrier ∩ Set.Iic s) s) :
    ∃ e : Fin (4 + a) ≃ Fin (a + 4),
      ∀ (b : ℕ) (s : ℝ), s ∈ D.carrier ∩ Set.Ioc t' t →
        ∀ v : Fin (a + 4) → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          J.value a b s x v = Evolution.Curvature.mixedCurvatureTensor S D a b s x (v ∘ e) := by
  classical
  refine ⟨mixedTimeCurvEquiv a, ?_⟩
  intro b
  induction b with
  | zero =>
      intro s _ v
      have hspat : J.value a 0 s x v =
          CurvatureOperator.Derivatives.curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric s) a x v :=
        congrArg (fun A => A x v) (J.spatial a s)
      have hiter := mixedTime_curv_apply_iterCov (M := M) (S.metric s) a x v
      have hnabla : DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S s a =
          iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) 4 (S.rm04 s) a :=
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S s a
      exact hspat.trans (hiter.trans
        (congrArg (fun A => A x (v ∘ mixedTimeCurvEquiv a)) hnabla.symm))
  | succ b ih =>
      intro s hs v
      set e := mixedTimeCurvEquiv a with hedef
      set A : ℝ → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + a) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x :=
        fun s => Evolution.Curvature.mixedCurvatureTensor S D a b s x with hAdef
      have hsc : s ∈ D.carrier := Set.mem_of_mem_inter_left hs
      have hst : t' < s := (Set.mem_of_mem_inter_right hs).1
      have hAdiff : DifferentiableWithinAt ℝ A D.carrier s := hdiff b s hs
      have hJtime := J.time a b s hsc x v
      have hmixed : Evolution.Curvature.mixedCurvatureTensor S D a (b + 1) s x =
          DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S.metric D.carrier A s := rfl
      have hstep := DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin_apply (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) S.metric
        (J := D.carrier) (A := A) (t := s) hAdiff (hcar s hs) (v ∘ e)
      have hev : HasDerivWithinAt (fun s : ℝ => A s (v ∘ e))
          (derivWithin A D.carrier s (v ∘ e)) D.carrier s :=
        (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (v ∘ e)).hasFDerivAt.comp_hasDerivWithinAt s
          hAdiff.hasDerivWithinAt
      have hevt : HasDerivWithinAt (fun s : ℝ => A s (v ∘ e))
          (derivWithin A D.carrier s (v ∘ e)) (D.carrier ∩ Set.Iic s) s :=
        hev.mono Set.inter_subset_left
      have hAe : derivWithin (fun s : ℝ => A s (v ∘ e)) D.carrier s =
          derivWithin A D.carrier s (v ∘ e) :=
        hev.derivWithin (hcar s hs)
      have hIH : (fun u : ℝ => J.value a b u x v) =ᶠ[𝓝[D.carrier ∩ Set.Iic s] s]
          (fun u : ℝ => A u (v ∘ e)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst),
          self_mem_nhdsWithin] with u hu hmem
        exact ih u ⟨Set.mem_of_mem_inter_left hmem, hu,
          (Set.mem_Iic.mp (Set.mem_of_mem_inter_right hmem)).trans
            (Set.mem_of_mem_inter_right hs).2⟩ v
      have hderiv : derivWithin (fun u : ℝ => J.value a b u x v)
          (D.carrier ∩ Set.Iic s) s =
          derivWithin (fun u : ℝ => A u (v ∘ e)) D.carrier s := by
        exact ((hevt.congr_of_eventuallyEq hIH (ih s hs v)).derivWithin
          (hint s hs)).trans hAe.symm
      have hsum : (∑ j : Fin (a + 4), J.value a b s x (Function.update v j
            (ricciEndAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s)
              (metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) x) (v j)))) =
          ∑ i : Fin (4 + a), A s (Function.update (v ∘ e) i
            (ricciSharp (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) x ((v ∘ e) i))) := by
        exact mixedTime_sum_update_equiv e (fun w => A s w)
          (fun w => J.value a b s x w)
          (ricciEndAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s)
            (metricRicciAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) x))
          (ricciSharp (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) x) (ih s hs)
          (ricciEndAt_metricRicciAt_eq_ricciSharp (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric s) x) v
      exact hJtime.trans
        ((congrArg₂ (fun d z : ℝ => d + z) hderiv hsum).trans hstep.symm)

omit [SigmaCompactSpace M] in
theorem mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_uniqueDiffWithinAt
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (J : MixedCurvatureJet S D) (a : ℕ) (x : M) {t' t : ℝ}
    (hdiff : ∀ q : ℕ, ∀ s ∈ D.carrier ∩ Set.Ioc t' t, DifferentiableWithinAt ℝ
      (fun u : ℝ => Evolution.Curvature.mixedCurvatureTensor S D a q u x) D.carrier s)
    (hcar : ∀ s ∈ D.carrier ∩ Set.Ioc t' t, UniqueDiffWithinAt ℝ D.carrier s)
    (hint : ∀ s ∈ D.carrier ∩ Set.Ioc t' t,
      UniqueDiffWithinAt ℝ (D.carrier ∩ Set.Iic s) s)
    (b : ℕ) (ht : t ∈ D.carrier ∩ Set.Ioc t' t) :
    J.norm a b t x = Evolution.Curvature.mixedCurvatureNorm S D a b t x := by
  classical
  obtain ⟨e, hrep⟩ :=
    exists_slotEquiv_mixedCurvatureJet_value_of_uniqueDiffWithinAt S J a x hdiff hcar hint
  have hfiber : J.value a b t x = (Evolution.Curvature.mixedCurvatureTensor S D a b t x).domDomCongr e := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    exact hrep b t ht v
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)))) := by
    have h' := metricInverseInBasis_of_orthonormal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (a + 4) (J.value a b t x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (4 + a) (Evolution.Curvature.mixedCurvatureTensor S D a b t x) := by
    rw [hfiber]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x basis hinv e
      (Evolution.Curvature.mixedCurvatureTensor S D a b t x)
  change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (a + 4) (J.value a b t x)) = _
  rw [hnorm]
  rfl

theorem mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_regular
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn S D)
    (J : MixedCurvatureJet S D) (a b : ℕ) (x : M) {t : ℝ} (ht : t ∈ D.regular) :
    J.norm a b t x = Evolution.Curvature.mixedCurvatureNorm S D a b t x := by
  obtain ⟨c₁, c₂, _htIcc, hIccnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (D.regular_isOpen.mem_nhds ht)
  have htIoo : t ∈ Set.Ioo c₁ c₂ := Icc_mem_nhds_iff.mp hIccnhds
  have hrange : ∀ s : ℝ, s ∈ D.carrier ∩ Set.Ioc c₁ t → s ∈ D.regular := by
    intro s hs
    exact hsub ⟨(Set.mem_of_mem_inter_right hs).1.le,
      (Set.mem_of_mem_inter_right hs).2.trans htIoo.2.le⟩
  refine mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_uniqueDiffWithinAt S J a x
    (t' := c₁) ?_ ?_ ?_ b ⟨D.regular_subset ht, htIoo.1, le_rfl⟩
  · intro q s hs
    obtain ⟨P, hP⟩ :=
      Evolution.Curvature.exists_mixed_curvature_jet_polynomials (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x)) a q
    have hd := (hP S hS s (hrange s hs) x (Module.finBasis ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x))).1
    have hd' : DifferentiableAt ℝ (fun u : ℝ => Evolution.Curvature.mixedCurvatureTensor S D a q u x) s := by
      simpa only [Evolution.Curvature.mixedCurvatureTensor] using hd
    exact hd'.differentiableWithinAt
  · intro s hs
    exact uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds (hrange s hs))
  · intro s hs
    have hst : c₁ < s := (Set.mem_of_mem_inter_right hs).1
    have hU : UniqueDiffWithinAt ℝ (Set.Ioc c₁ s) s :=
      (uniqueDiffOn_Ioc c₁ s).uniqueDiffWithinAt ⟨hst, le_rfl⟩
    refine hU.mono (fun u hu => ⟨?_, hu.2⟩)
    exact D.regular_subset (hsub ⟨hu.1.le,
      hu.2.trans ((Set.mem_of_mem_inter_right hs).2.trans htIoo.2.le)⟩)

end Bridge

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

open Set
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

theorem high_curvature_derivatives_of_mixedCurvatureNorm_bound (a b : ℕ)
    (h : ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (_hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
              (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧
              DifferentialGeometry.RicciFlow.Evolution.Curvature.mixedCurvatureNorm
                  S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y ≤
                C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b)) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] (T : ℝ) (hT : 0 < T)
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (_hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (_o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ J : MixedCurvatureJet S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT), ∀ x t,
          t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x
              (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧ J.norm a b t y ≤
              C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by
  obtain ⟨C, eta, hC, heta, hbound⟩ := h
  refine ⟨C, eta, hC, heta, ?_⟩
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨Q0, hQ0, hmain⟩ := hbound M T hT S hS o
  refine ⟨Q0, hQ0, fun J x t ht hQ y hy => ?_⟩
  obtain ⟨hpos, hnorm⟩ := hmain x t ht hQ y hy
  have hbridge : J.norm a b t y =
      DifferentialGeometry.RicciFlow.Evolution.Curvature.mixedCurvatureNorm
        S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) a b t y :=
    DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.mixedCurvatureJet_norm_eq_mixedCurvatureNorm_of_regular
      S hS J a b y (by simpa only [Analysis.TimeInterval.RealTimeInterval.closedOpen] using ht)
  exact ⟨hpos, by rw [hbridge]; exact hnorm⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
