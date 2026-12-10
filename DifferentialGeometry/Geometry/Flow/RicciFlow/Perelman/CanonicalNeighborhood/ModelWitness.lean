module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Hamilton

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open _root_.Bundle
open scoped _root_.Manifold ContDiff ENNReal

section Compactness

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem movingShi_of_ancient_kappa_solution
    (F : PointedFlowData.{u, uE, uH} (I := I) D) {kappa C Cn : Real}
    (hF : IsAncientKappaSolution (I := I) kappa F)
    (hC : PointedFlowScalarBounded (I := I) F C)
    (hCn : 0 ≤ Cn)
    (hrm : PointedFlowRmNormLeScalar (I := I) F Cn)
    {alpha beta psi : Real}
    (hab : alpha < beta) (hbp : beta ≤ psi) (hpsi : psi < 0) (N : Nat) :
    ∃ KShi : Real, 0 ≤ KShi ∧
      letI : TopologicalSpace F.M := F.topology
      letI : ChartedSpace H F.M := F.charted
      letI : IsManifold I ∞ F.M := F.smooth
      letI : IsManifold I 1 F.M :=
        IsManifold.of_le (I := I) (M := F.M) (n := (∞ : WithTop ℕ∞))
          (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      letI : IsManifold I 2 F.M :=
        IsManifold.of_le (I := I) (M := F.M) (n := (∞ : WithTop ℕ∞))
          (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
        change IsManifold I ∞ F.M
        infer_instance
      letI : SigmaCompactSpace F.M := F.sigmaCompact
      letI : T2Space F.M := F.t2
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I) Set.univ beta psi
        (fun _ t => F.S.metric t) N KShi := by
  have hslab : Set.Icc alpha psi ⊆ D.carrier := by
    rw [hF.carrier_eq]
    intro s hs
    exact Set.mem_Iic.2 (le_trans hs.2 hpsi.le)
  have hreg : Set.Ioc alpha psi ⊆ D.regular := by
    rw [hF.regular_eq]
    intro s hs
    exact Set.mem_Iio.2 (lt_of_le_of_lt hs.2 hpsi)
  have halpha : alpha ∈ D.carrier := by
    rw [hF.carrier_eq]
    exact Set.mem_Iic.2 (by linarith)
  have hbound := pointedFlowRmNormSqBounded_of_scalarBounded (I := I) F hCn hC hrm
  have hcurv : ∀ t ∈ Set.Icc alpha psi, ∀ y : F.M,
      F.rmNormSq (I := I) t y ≤ (Cn * C) ^ 2 := fun t ht y => hbound t (hslab ht) y
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.movingShi_complete (I := I) F hab hbp hslab hreg (hF.complete alpha halpha)
    (by positivity) hcurv N

theorem exists_pointed_limit_of_scalar_normalized
    {alpha b : Real} (h0 : (0 : Real) ∈ Set.Ioo alpha b)
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.openInterval alpha b 0 h0)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hcurv : FlowCurvatureBoundedOnCompactWindows (I := I) X)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      ConnectedSpace (X.term k).M)
    (hnorm : ∀ k : Nat, PointedFlowScalarAtBase (I := I) (X.term k) 1) :
    ∃ L : PointedFlowData.{u, uE, uH} (I := I) X.D, ∃ subseq : Nat → Nat,
      StrictMono subseq ∧ Nonempty (SmoothCGHConverges (I := I) X L subseq) ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
          PointedFlowScalarAtBase (I := I) L 1 := by
  obtain ⟨L, subseq, hmono, hconvNe, hcompleteL⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.compactnessSolution (I := I) h0 X hD hcomplete hcurv hinj hconn
  obtain ⟨conv⟩ := hconvNe
  refine ⟨L, subseq, hmono, ⟨conv⟩, hcompleteL, ?_⟩
  have hzero : (0 : Real) ∈ X.D.carrier := by
    rw [hD]
    exact h0
  have hlim := conv.scalar_converges 0 hzero L.basepoint
  have hbase : ∀ k : Nat,
      conv.spatial.maps.map (I := I) k L.basepoint = (X.term (subseq k)).basepoint :=
    fun k => conv.spatial.maps.basepoint_map k
  have hconst : Filter.Tendsto (fun _ : Nat => (1 : Real)) Filter.atTop
      (nhds (letI : TopologicalSpace L.M := L.topology
             letI : ChartedSpace H L.M := L.charted
             letI : IsManifold I ∞ L.M := L.smooth
             letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.M := by
               change IsManifold I ∞ L.M
               infer_instance
             letI : SigmaCompactSpace L.M := L.sigmaCompact
             letI : T2Space L.M := L.t2
             L.S.scalar 0 L.basepoint)) := by
    refine hlim.congr ?_
    intro k
    rw [hbase k]
    exact hnorm (subseq k)
  exact tendsto_nhds_unique hconst tendsto_const_nhds

end Compactness

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
