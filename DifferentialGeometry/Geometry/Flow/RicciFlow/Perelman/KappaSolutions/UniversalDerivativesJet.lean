module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TimeJetFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeEstimates
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic

@[expose] public section

section MixedCurvatureJet

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

structure MixedCurvatureJet (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M)) (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval) where
  value : ∀ a : ℕ, ℕ → ℝ → Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := M) (n := ∞) (a + 4)
  spatial : ∀ a t, value a 0 t = curvCovDeriv (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) a
  time : ∀ a b t, t ∈ D.carrier → ∀ x (v : Fin (a + 4) → TangentSpace Topology.Manifold.ThreeSpaceModel x),
    value a (b + 1) t x v = derivWithin (fun s => value a b s x v) (D.carrier ∩ Set.Iic t) t +
      ∑ j : Fin (a + 4), value a b t x (Function.update v j
        (ricciEndAt (S.metric t) (metricRicciAt (S.metric t) x) (v j)))

def MixedCurvatureJet.norm {S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M)}
    (J : MixedCurvatureJet S D) (a b : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x (a + 4) (J.value a b t x))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end MixedCurvatureJet

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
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

end RicciEnd

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance bridgeC1 : IsManifold Topology.Manifold.ThreeSpaceModel 1 M :=
  IsManifold.of_le (I := Topology.Manifold.ThreeSpaceModel) (M := M) (n := ∞) (by decide)

private local instance bridgeC2 : IsManifold Topology.Manifold.ThreeSpaceModel 2 M :=
  IsManifold.of_le (I := Topology.Manifold.ThreeSpaceModel) (M := M) (n := ∞) (by decide)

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
    (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M))
    (J : MixedCurvatureJet S ancientTimeInterval) (a : ℕ) (x : M)
    (hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ (fun s : ℝ => mixedCurvatureTensor S ancientTimeInterval a q s x) (Iic 0) t) :
    ∃ e : Fin (4 + a) ≃ Fin (a + 4), ∀ (b : ℕ) (t : ℝ), t ≤ 0 →
      ∀ v : Fin (a + 4) → TangentSpace Topology.Manifold.ThreeSpaceModel x,
        J.value a b t x v = mixedCurvatureTensor S ancientTimeInterval a b t x (v ∘ e) := by
  classical
  refine ⟨curvEquiv a, ?_⟩
  intro b
  induction b with
  | zero =>
      intro t _ v
      have hspat : J.value a 0 t x v = curvCovDeriv (I := Topology.Manifold.ThreeSpaceModel) (M := M) (S.metric t) a x v :=
        congrArg (fun A => A x v) (J.spatial a t)
      have hiter := curv_apply_iterCov (I := Topology.Manifold.ThreeSpaceModel) (M := M) (S.metric t) a x v
      have hnabla : nablaKRm04Field (I := Topology.Manifold.ThreeSpaceModel) S t a =
          iterCov (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) 4 (S.rm04 t) a :=
        nablaKRm_eq_iterCov (I := Topology.Manifold.ThreeSpaceModel) S t a
      rw [hspat, hiter]
      change (iterCov (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := Topology.Manifold.ThreeSpaceModel) (M := M)
          (S.metric t)) a x) (v ∘ curvEquiv a) = _
      rw [mixedCurvatureTensor_zero]
      exact congrArg (fun A => A x (v ∘ curvEquiv a)) hnabla.symm
  | succ b ih =>
      intro t ht v
      set e := curvEquiv a with hedef
      set A : ℝ → Tensor0SSpace (4 + a) Topology.Manifold.ThreeSpaceModel x :=
        fun s => mixedCurvatureTensor S ancientTimeInterval a b s x with hAdef
      have hcar : ancientTimeInterval.carrier = Iic (0 : ℝ) := ancientTimeInterval_carrier
      have htc : t ∈ ancientTimeInterval.carrier := by
        rw [hcar]; exact mem_Iic.mpr ht
      have hAdiff : DifferentiableWithinAt ℝ A (Iic (0 : ℝ)) t := hdiff b t ht
      have huniq : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) t :=
        uniqueDiffOn_Iic (0 : ℝ) t (mem_Iic.mpr ht)
      have hJtime := J.time a b t htc x v
      have hmixed : mixedCurvatureTensor S ancientTimeInterval a (b + 1) t x =
          metricTimeDerivWithin (I := Topology.Manifold.ThreeSpaceModel) S.metric ancientTimeInterval.carrier A t := rfl
      have hstep := metricTimeDerivWithin_apply (I := Topology.Manifold.ThreeSpaceModel) (M := M) S.metric
        (J := ancientTimeInterval.carrier) (A := A) (t := t)
        (by rw [hcar]; exact hAdiff) (by rw [hcar]; exact huniq) (v ∘ e)
      have hderiv : derivWithin (fun s : ℝ => J.value a b s x v)
          (ancientTimeInterval.carrier ∩ Iic t) t =
          derivWithin (fun s : ℝ => A s (v ∘ e)) ancientTimeInterval.carrier t := by
        rw [hcar]
        exact bridge_derivWithin_Iic_eval A (tensor0SEvalCLM (I := Topology.Manifold.ThreeSpaceModel) (v ∘ e))
          (fun s : ℝ => J.value a b s x v) ht hAdiff (fun s hs => ih s hs v)
      have hsum : (∑ j : Fin (a + 4), J.value a b t x (Function.update v j
            (ricciEndAt (I := Topology.Manifold.ThreeSpaceModel) (S.metric t)
              (metricRicciAt (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x) (v j)))) =
          ∑ i : Fin (4 + a), A t (Function.update (v ∘ e) i
            (ricciSharp (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x ((v ∘ e) i))) :=
        bridge_sum_update_comp_equiv e v (fun w => J.value a b t x w) (A t)
          (ricciEndAt (I := Topology.Manifold.ThreeSpaceModel) (S.metric t)
            (metricRicciAt (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x))
          (ricciSharp (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x)
          (ricciEndAt_metricRicciAt_eq_ricciSharp (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x)
          (fun w => ih t ht w)
      rw [hJtime, hmixed, hstep, hderiv, hsum]

omit [SigmaCompactSpace M] in
theorem mixedCurvatureJet_norm_eq
    (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M))
    (J : MixedCurvatureJet S ancientTimeInterval) (a : ℕ) (x : M)
    (hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ (fun s : ℝ => mixedCurvatureTensor S ancientTimeInterval a q s x) (Iic 0) t)
    (b : ℕ) {t : ℝ} (ht : t ≤ 0) :
    J.norm a b t x = mixedCurvatureNorm S ancientTimeInterval a b t x := by
  classical
  obtain ⟨e, hrep⟩ := exists_slotEquiv_mixedCurvatureJet_value S J a x hdiff
  have hfiber : J.value a b t x =
      (mixedCurvatureTensor S ancientTimeInterval a b t x).domDomCongr e := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    exact hrep b t ht v
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x
  have hinv : MetricInverseInBasis (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace Topology.Manifold.ThreeSpaceModel x)))) := by
    have h' := metricInverseInBasis_of_orthonormal (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hnorm : normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x (a + 4) (J.value a b t x) =
      normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x (4 + a) (mixedCurvatureTensor S ancientTimeInterval a b t x) := by
    rw [hfiber]
    exact normSq0S_domDomCongr (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x basis hinv e
      (mixedCurvatureTensor S ancientTimeInterval a b t x)
  change Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.metric t) x (a + 4) (J.value a b t x)) = _
  rw [hnorm]
  rfl

end Bridge

section Slot

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private local instance slotC1 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D) : IsManifold Topology.Manifold.ThreeSpaceModel 1 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance slotC2 {D : RealTimeInterval}
    (P : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) D) : IsManifold Topology.Manifold.ThreeSpaceModel 2 P.M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem ancientKappa_mixedCurvatureTensor_differentiableWithinAt
    {kappa : ℝ} (P : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    (hP : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa P) (hbase : PointedFlowScalarAtBase P 1)
    (p q : ℕ) {t : ℝ} (ht : t ≤ 0) :
    DifferentiableWithinAt ℝ
      (fun s : ℝ => mixedCurvatureTensor P.S ancientTimeInterval p q s P.basepoint) (Iic 0) t := by
  refine Eq.ndrec (motive := fun _ : ℝ =>
    DifferentiableWithinAt ℝ
      (fun s : ℝ => mixedCurvatureTensor P.S ancientTimeInterval p q s P.basepoint) (Iic 0) t) ?_ hbase
  obtain ⟨A, hA⟩ := exists_ancient_mixed_curvature_fields P.S P.isSolution
    hP.carrier_eq hP.regular_eq p
  exact ((hA q t ht P.basepoint).2.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      (fun s hs => (hA q s hs P.basepoint).1.symm))
    (hA q t ht P.basepoint).1.symm).differentiableWithinAt

theorem ancientKappa_universal_derivatives_jet (a b : ℕ) {C : ℝ}
    (hU : UniversalMixedJetBound.{u} a b C) :
    ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S ancientTimeInterval, J.norm a b 0 P.basepoint ≤ C := by
  intro kappa _ P hP hbase J
  have hdiff : ∀ (q : ℕ) (t : ℝ), t ≤ 0 →
      DifferentiableWithinAt ℝ
        (fun s : ℝ => mixedCurvatureTensor P.S ancientTimeInterval a q s P.basepoint) (Iic 0) t :=
    fun q t ht =>
      ancientKappa_mixedCurvatureTensor_differentiableWithinAt P hP hbase a q ht
  have hbridge : J.norm a b 0 P.basepoint =
      mixedCurvatureNorm P.S ancientTimeInterval a b 0 P.basepoint :=
    mixedCurvatureJet_norm_eq P.S J a P.basepoint hdiff b le_rfl
  have hjet := hU kappa P hP 0 le_rfl P.basepoint
  have hscalar : P.S.scalar 0 P.basepoint = 1 := hbase
  rw [hscalar, Real.one_rpow, mul_one] at hjet
  rw [hbridge]
  exact hjet

theorem exists_kappa_universal_derivatives_of_round (a b : ℕ) {C₁ : ℝ}
    (hround : RoundMixedJetBound.{u} a b C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S ancientTimeInterval, J.norm a b 0 P.basepoint ≤ C := by
  obtain ⟨C, hC, hU⟩ := exists_universal_mixed_jet_bound.{u} a b hround
  exact ⟨C, hC, ancientKappa_universal_derivatives_jet a b hU⟩

end Slot

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
