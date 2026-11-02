import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MixedCurvatureJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeEstimates
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Neck.ModelWitness
import DifferentialGeometry.Topology.Manifold.WorldBridges
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Tower

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u uE uH

private def curvEquiv : (m : ℕ) → Fin (4 + m) ≃ Fin (m + 4)
  | 0 => Equiv.refl _
  | (m + 1) => frontExtendEquiv (curvEquiv m)

private theorem curvEquiv_eq_tower : ∀ m : ℕ,
    curvEquiv m = curvatureTowerSlotEquiv m
  | 0 => rfl
  | (m + 1) => by
      change frontExtendEquiv (curvEquiv m) =
        frontExtendEquiv (curvatureTowerSlotEquiv m)
      rw [curvEquiv_eq_tower m]

section TowerBridge

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

private local instance towerBridgeC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

private local instance towerBridgeC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curv_apply_iterCov (g : SmoothRiemannianMetric I M) :
    ∀ (m : ℕ) (x : M) (v : Fin (m + 4) → TangentSpace I x),
      curvCovDeriv (I := I) (M := M) g m x v =
        (ContinuousMultilinearMap.domDomCongr (curvEquiv m)
          ((iterCov (I := I) g 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04
              (I := I) (M := M) g) m) x)) v := by
  intro m x v
  rw [curvCovDeriv_eq_domDomCongr_iterCov (I := I) (M := M) g m x v]
  rw [← curvEquiv_eq_tower m]

end TowerBridge

section RicciEnd

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

theorem ricciEndAt_metricRicciAt_eq_ricciSharp
    (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    ricciEndAt (I := I) g (metricRicciAt (I := I) g x) w = ricciSharp (I := I) g x w := by
  refine Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq g (fun z => ?_)
  rw [ricciEnd_inner (I := I) g (metricRicciAt (I := I) g x) w z,
    metricRicciAt_apply_eq_ricciTensor (I := I) g x w z,
    inner_ricciSharp (I := I) g x w z]

end RicciEnd

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance bridgeThreeSpaceNeZero : NeZero (Module.finrank ℝ ThreeSpace) :=
  ⟨by rw [finrank_threeSpace_eq_three]; norm_num⟩

private local instance bridgeC1 : IsManifold ThreeSpaceModel 1 M :=
  IsManifold.of_le (I := ThreeSpaceModel) (M := M) (n := ∞) (by decide)

private local instance bridgeC2 : IsManifold ThreeSpaceModel 2 M :=
  IsManifold.of_le (I := ThreeSpaceModel) (M := M) (n := ∞) (by decide)

private theorem bridge_derivWithin_Iic_eval
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F) (L : F →L[ℝ] ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0)
    (hA : DifferentiableWithinAt ℝ A (Iic (0 : ℝ)) t)
    (hf : ∀ s : ℝ, s ≤ 0 → f s = L (A s)) :
    derivWithin f (Iic (0 : ℝ) ∩ Iic t) t =
      derivWithin (fun s : ℝ => L (A s)) (Iic (0 : ℝ)) t := by
  have huniq : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) t :=
    uniqueDiffOn_Iic (0 : ℝ) t (mem_Iic.mpr ht)
  have huniqt : UniqueDiffWithinAt ℝ (Iic t) t :=
    uniqueDiffOn_Iic t t (mem_Iic.mpr le_rfl)
  have hev : HasDerivWithinAt (fun s : ℝ => L (A s))
      (L (derivWithin A (Iic (0 : ℝ)) t)) (Iic (0 : ℝ)) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hA.hasDerivWithinAt
  have hevt := hev.mono (Iic_subset_Iic.mpr ht)
  have hset : Iic (0 : ℝ) ∩ Iic t = Iic t :=
    inter_eq_self_of_subset_right (Iic_subset_Iic.mpr ht)
  calc
    derivWithin f (Iic (0 : ℝ) ∩ Iic t) t =
        derivWithin (fun s : ℝ => L (A s)) (Iic t) t := by
      rw [hset]
      refine derivWithin_congr (fun s hs => ?_) ?_
      · exact hf s (le_trans (mem_Iic.mp hs) ht)
      · exact hf t ht
    _ = derivWithin (fun s : ℝ => L (A s)) (Iic (0 : ℝ)) t := by
      rw [hevt.derivWithin huniqt, hev.derivWithin huniq]

private theorem bridge_sum_update_comp_equiv
    {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (v : κ → V) (f : (κ → V) → ℝ) (g : (ι → V) → ℝ)
    (R Q : V → V) (hR : ∀ w, R w = Q w)
    (hf : ∀ w, f w = g (w ∘ e)) :
    (∑ j : κ, f (Function.update v j (R (v j)))) =
      ∑ i : ι, g (Function.update (v ∘ e) i (Q ((v ∘ e) i))) := by
  refine (Fintype.sum_equiv e
    (fun i => g (Function.update (v ∘ e) i (Q ((v ∘ e) i))))
    (fun j => f (Function.update v j (R (v j)))) ?_).symm
  intro i
  rw [hf, hR, Function.update_comp_equiv v e (e i) _, Equiv.symm_apply_apply]
  rfl

omit [SigmaCompactSpace M] in
theorem exists_slotEquiv_mixedCurvatureJet_value
    (S : SolutionOn (I := ThreeSpaceModel) (M := M) ancientTimeInterval)
    (J : MixedCurvatureJet S) (a : ℕ) (x : M)
    (hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ (fun s : ℝ => mixedCurvatureTensor S a q s x) (Iic 0) t) :
    ∃ e : Fin (4 + a) ≃ Fin (a + 4), ∀ (b : ℕ) (t : ℝ), t ≤ 0 →
      ∀ v : Fin (a + 4) → TangentSpace ThreeSpaceModel x,
        J.value a b t x v = mixedCurvatureTensor S a b t x (v ∘ e) := by
  classical
  refine ⟨curvEquiv a, ?_⟩
  intro b
  induction b with
  | zero =>
      intro t _ v
      have hspat : J.value a 0 t x v = curvCovDeriv (I := ThreeSpaceModel) (M := M) (S.base.metric t) a x v :=
        congrArg (fun A => A x v) (J.spatial a t)
      have hiter := curv_apply_iterCov (I := ThreeSpaceModel) (M := M) (S.base.metric t) a x v
      have hnabla : nablaKRm04Field (I := ThreeSpaceModel) S t a =
          iterCov (I := ThreeSpaceModel) (S.base.metric t) 4 (S.base.rm04 t) a :=
        nablaKRm_eq_iterCov (I := ThreeSpaceModel) S t a
      rw [hspat, hiter]
      change (iterCov (I := ThreeSpaceModel) (S.base.metric t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := ThreeSpaceModel) (M := M)
          (S.base.metric t)) a x) (v ∘ curvEquiv a) = _
      rw [mixedCurvatureTensor_zero]
      exact congrArg (fun A => A x (v ∘ curvEquiv a)) hnabla.symm
  | succ b ih =>
      intro t ht v
      set e := curvEquiv a with hedef
      set A : ℝ → Tensor0SSpace (4 + a) ThreeSpaceModel x :=
        fun s => mixedCurvatureTensor S a b s x with hAdef
      have hcar : ancientTimeInterval.carrier = Iic (0 : ℝ) := ancientTimeInterval_carrier
      have htc : t ∈ ancientTimeInterval.carrier := by
        rw [hcar]; exact mem_Iic.mpr ht
      have hAdiff : DifferentiableWithinAt ℝ A (Iic (0 : ℝ)) t := hdiff b t ht
      have huniq : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) t :=
        uniqueDiffOn_Iic (0 : ℝ) t (mem_Iic.mpr ht)
      have hJtime := J.time a b t htc x v
      have hmixed : mixedCurvatureTensor S a (b + 1) t x =
          metricTimeDerivWithin (I := ThreeSpaceModel) S.base.metric ancientTimeInterval.carrier A t := rfl
      have hstep := metricTimeDerivWithin_apply (I := ThreeSpaceModel) (M := M) S.base.metric
        (J := ancientTimeInterval.carrier) (A := A) (t := t)
        (by rw [hcar]; exact hAdiff) (by rw [hcar]; exact huniq) (v ∘ e)
      have hderiv : derivWithin (fun s : ℝ => J.value a b s x v)
          (ancientTimeInterval.carrier ∩ Iic t) t =
          derivWithin (fun s : ℝ => A s (v ∘ e)) ancientTimeInterval.carrier t := by
        rw [hcar]
        exact bridge_derivWithin_Iic_eval A (tensor0SEvalCLM (I := ThreeSpaceModel) (v ∘ e))
          (fun s : ℝ => J.value a b s x v) ht hAdiff (fun s hs => ih s hs v)
      have hsum : (∑ j : Fin (a + 4), J.value a b t x (Function.update v j
            (ricciEndAt (I := ThreeSpaceModel) (S.base.metric t)
              (metricRicciAt (I := ThreeSpaceModel) (S.base.metric t) x) (v j)))) =
          ∑ i : Fin (4 + a), A t (Function.update (v ∘ e) i
            (ricciSharp (I := ThreeSpaceModel) (S.base.metric t) x ((v ∘ e) i))) :=
        bridge_sum_update_comp_equiv e v (fun w => J.value a b t x w) (A t)
          (ricciEndAt (I := ThreeSpaceModel) (S.base.metric t)
            (metricRicciAt (I := ThreeSpaceModel) (S.base.metric t) x))
          (ricciSharp (I := ThreeSpaceModel) (S.base.metric t) x)
          (ricciEndAt_metricRicciAt_eq_ricciSharp (I := ThreeSpaceModel) (S.base.metric t) x)
          (fun w => ih t ht w)
      rw [hJtime, hmixed, hstep, hderiv, hsum]

omit [SigmaCompactSpace M] in
theorem mixedCurvatureJet_norm_eq
    (S : SolutionOn (I := ThreeSpaceModel) (M := M) ancientTimeInterval)
    (J : MixedCurvatureJet S) (a : ℕ) (x : M)
    (hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ (fun s : ℝ => mixedCurvatureTensor S a q s x) (Iic 0) t)
    (b : ℕ) {t : ℝ} (ht : t ≤ 0) :
    J.norm a b t x = mixedCurvatureNorm S a b t x := by
  classical
  obtain ⟨e, hrep⟩ := exists_slotEquiv_mixedCurvatureJet_value S J a x hdiff
  have hfiber : J.value a b t x =
      (mixedCurvatureTensor S a b t x).domDomCongr e := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    exact hrep b t ht v
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := ThreeSpaceModel) (S.base.metric t) x
  have hinv : MetricInverseInBasis (I := ThreeSpaceModel) (S.base.metric t) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace ThreeSpaceModel x)))) := by
    have h' := metricInverseInBasis_of_orthonormal (I := ThreeSpaceModel) (S.base.metric t) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hnorm : normSq0S (I := ThreeSpaceModel) (S.base.metric t) x (a + 4) (J.value a b t x) =
      normSq0S (I := ThreeSpaceModel) (S.base.metric t) x (4 + a) (mixedCurvatureTensor S a b t x) := by
    rw [hfiber]
    exact normSq0S_domDomCongr (I := ThreeSpaceModel) (S.base.metric t) x basis hinv e
      (mixedCurvatureTensor S a b t x)
  change Real.sqrt (normSq0S (I := ThreeSpaceModel) (S.base.metric t) x (a + 4) (J.value a b t x)) = _
  rw [hnorm]
  rfl

end Bridge

section Slot

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private local instance slotThreeSpaceNeZero : NeZero (Module.finrank ℝ ThreeSpace) :=
  ⟨by rw [finrank_threeSpace_eq_three]; norm_num⟩

private local instance slotC1 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) D) : IsManifold ThreeSpaceModel 1 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance slotC2 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) D) : IsManifold ThreeSpaceModel 2 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem ancientKappa_mixedCurvatureTensor_differentiableWithinAt
    {kappa : ℝ} (P : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval)
    (hP : IsAncientKappaSolution (I := ThreeSpaceModel) kappa P) (hbase : PointedFlowScalarAtBase P 1)
    (p q : ℕ) {t : ℝ} (ht : t ≤ 0) :
    DifferentiableWithinAt ℝ
      (fun s : ℝ => mixedCurvatureTensor P.S p q s P.basepoint) (Iic 0) t := by
  obtain ⟨_, _, hbound⟩ := exists_normalized_klim_mixed_jet_bound (I := ThreeSpaceModel)
    finrank_threeSpace_eq_three kappa 0 le_rfl p q
  exact (hbound ancientTimeInterval P
    (ancientKappaThree_toKLim P hP finrank_threeSpace_eq_three) hbase t ht P.basepoint
    (by simp [riemannianEDistOf_self])).1

theorem ancientKappa_universal_derivatives_jet (a b : ℕ) {C : ℝ}
    (hU : UniversalMixedJetBound.{u} a b C) :
    ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution (I := ThreeSpaceModel) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S, J.norm a b 0 P.basepoint ≤ C := by
  intro kappa _ P hP hbase J
  have hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ
        (fun s : ℝ => mixedCurvatureTensor P.S a q s P.basepoint) (Iic 0) t :=
    fun q t ht =>
      ancientKappa_mixedCurvatureTensor_differentiableWithinAt P hP hbase a q ht
  have hbridge : J.norm a b 0 P.basepoint =
      mixedCurvatureNorm P.S a b 0 P.basepoint :=
    mixedCurvatureJet_norm_eq P.S J a P.basepoint hdiff b le_rfl
  have hjet := hU kappa P hP 0 le_rfl P.basepoint
  have hscalar : P.S.scalar 0 P.basepoint = 1 := hbase
  rw [hscalar, Real.one_rpow, mul_one] at hjet
  rw [hbridge]
  exact hjet

theorem exists_kappa_universal_derivatives_of_round (a b : ℕ) {C₁ : ℝ}
    (hround : RoundMixedJetBound.{u} a b C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution (I := ThreeSpaceModel) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S, J.norm a b 0 P.basepoint ≤ C := by
  obtain ⟨C, hC, hU⟩ := exists_universal_mixed_jet_bound.{u} a b hround
  exact ⟨C, hC, ancientKappa_universal_derivatives_jet a b hU⟩

end Slot

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
