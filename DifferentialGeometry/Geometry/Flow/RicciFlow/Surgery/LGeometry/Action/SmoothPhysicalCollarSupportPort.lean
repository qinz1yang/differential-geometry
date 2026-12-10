module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.WithTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import DifferentialGeometry.Analysis.Parabolic.PhysicalClock
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.CollarCompetitors
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.FiniteJointBranchJetsPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.InterleavedJointAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothCollarSupportPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.FiniteJointRayTracePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.WeightedCollarActionPort
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uP uTag

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem endpoint_branch_jets_of_reindex
    {n : ℕ} {Tag : Type uTag} {M0 : Tag → Type u}
    [∀ k, TopologicalSpace (M0 k)] [∀ k, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (M0 k)]
    [∀ k, IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (M0 k)] [∀ k, T2Space (M0 k)]
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (D0 : Tag → Analysis.TimeInterval.RealTimeInterval)
    (S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k))
    (hS0 : ∀ k, IsSolutionOn (S0 k) (D0 k)) (T : ℝ)
    (rho : Fin (n + 1) → Tag) (k : Tag) (hk : rho (Fin.last n) = k) :
    let M : Fin (n + 1) → Type u := fun i => M0 (rho i);
    let D : Fin (n + 1) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (rho i);
    let S : (i : Fin (n + 1)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
      fun i => S0 (rho i);
    ∀ (f : (i : Fin (n + 1)) → P × ℝ → M i)
    (g0 : (k : Tag) → P × ℝ → M0 k)
    (_hfamily : ∀ i, f i = g0 (rho i))
    (_hf : ∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (8 : ℕ) (f i))
    (a b : Fin (n + 1) → ℝ)
    (_hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) (D i) T
      (fun r => f i (0, r)) (uIcc (a i) (b i)))
    (Phi : (i : Fin n) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M i.castSucc) (M i.succ) ∞)
    (_hmetric : ∀ (i : Fin n) (x : M i.castSucc), x ∈ (Phi i).source →
      ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      ((S i.castSucc).metric (T - (b i.castSucc) ^ 2)).inner x V W =
        ((S i.succ).metric (T - (a i.succ) ^ 2)).inner (Phi i x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x V)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x W))
    (_hjoin : ∀ᶠ z in 𝓝 (0 : P), ∀ i : Fin n,
      f i.castSucc (z, b i.castSucc) ∈ (Phi i).source ∧
      Phi i (f i.castSucc (z, b i.castSucc)) = f i.succ (z, a i.succ))
    (_hvelocity : ∀ i : Fin n,
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
        (f i.castSucc (0, b i.castSucc))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => f i.castSucc (0, r)) (b i.castSucc)) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => f i.succ (0, r)) (a i.succ))
    (p : M 0)
    (_hfirst : (fun z => f 0 (z, a 0)) =ᶠ[𝓝 (0 : P)] fun _ => p)
    (C : ℝ) {V : Set P}
    (K : Fin (n + 1) → Set ℝ) (_hK : ∀ i, IsOpen (K i))
    (_hKconn : ∀ i, IsPreconnected (K i))
    (_ha : ∀ i, a i ∈ K i) (_hb : ∀ i, b i ∈ K i)
    (_hreg : ∀ i r, r ∈ K i → T - r ^ 2 ∈ (D i).regular)
    (q : M0 k) (B : P ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (_hexp : (fun z => g0 k (z, b (Fin.last n))) =ᶠ[𝓝 (0 : P)]
      (fun z => expMap ((S0 k).metric (T - (b (Fin.last n)) ^ 2))
        q (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B z)))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ P)
    (_hON : ∀ i j,
      ((S0 k).metric (T - (b (Fin.last n)) ^ 2)).inner q
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B (basis i)) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B (basis j)) =
          if i = j then 1 else 0)
    {U : Set (M0 k × ℝ)}
    {psi : M0 k × ℝ → P} {F : M0 k × ℝ → ℝ}
    (_hU : IsOpen U) (_hqU : (q, b (Fin.last n)) ∈ U)
    (_hpsi : ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) 2 psi U)
    (_hF : ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U)
    (_hpsi0 : psi (q, b (Fin.last n)) = 0)
    (_hdata : ∀ z ∈ U, psi z ∈ V ∧ z.2 ∈ K (Fin.last n) ∧
      g0 k (psi z, z.2) = z.1 ∧
      F z = C + finiteJointAction S T f a b (psi z, z.2)),
    let v := b (Fin.last n)
    let g := (S0 k).metric (T - v ^ 2)
    let velocity : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
      show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => g0 k (0, r)) v
    let clock := 2 * v ^ 2 * (S0 k).scalar (T - v ^ 2) q -
      (1 / 2 : ℝ) * g.inner q velocity velocity
    HasMFDerivAt (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (q, v)
      ((g.inner q velocity).comp (ContinuousLinearMap.fst ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) +
        clock • ContinuousLinearMap.snd ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) ∧
    gradientFun g (fun y => F (y, v)) q = velocity ∧
    HasDerivAt (fun w => F (q, w)) clock v ∧
    (∀ ξ : P, abstractHessian g (fun y => F (y, v)) q
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B ξ) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B ξ) =
        2 * ∑ i : Fin (n + 1), lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0) (a i) (b i)) ∧
    laplacian (leviCivitaConnection g) g (fun y => F (y, v)) q =
      2 * ∑ i : Fin (n + 1), ∑ k : Idx,
        lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0) (a i) (b i) ∧
    (∀ ξ : P, (fun u : ℝ => F (expMap g q (u • (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B ξ)), v))
      =ᶠ[𝓝 0] (fun u => C + finiteJointAction S T f a b (u • ξ, v))) := by
  intro M D S f g0 hfamily hf a b hgeo Phi hmetric hjoin hvelocity p hfirst C V
    K hK hKconn ha hb hreg q B hexp Idx _ _ basis hON U psi F hU hqU hpsi hF hpsi0 hdata
  subst k
  have hfeq : f = fun i => g0 (rho i) := funext hfamily
  subst hfeq
  have hexp' : (fun z => g0 (rho (Fin.last n)) (z, b (Fin.last n))) =ᶠ[𝓝 (0 : P)]
      (fun z => expMap ((S (Fin.last n)).metric (T - (b (Fin.last n)) ^ 2))
        q (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from B z)) := by
    exact hexp
  have hdata' : ∀ z ∈ U, psi z ∈ V ∧ z.2 ∈ K (Fin.last n) ∧
      g0 (rho (Fin.last n)) (psi z, z.2) = z.1 ∧
      F z = C + finiteJointAction S T (fun i => g0 (rho i)) a b (psi z, z.2) := by
    exact hdata
  exact
    finiteJointAction_endpoint_branch_jets S (fun i => hS0 (rho i)) T (fun i => g0 (rho i))
      hf a b hgeo
      Phi hmetric hjoin hvelocity p hfirst C K hK hKconn ha hb hreg q B hexp'
      basis hON hU hqU hpsi hF hpsi0 hdata'

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_smooth_collar_cost_support_with_jets
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first)) (Bfloor : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -Bfloor ≤ metricScalarAt (H.stageMetric j t) x) :
    let Jstage := H.StageInterval first last;
    let Eevent := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : Eevent) : Jstage := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : Eevent) : Jstage := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : Jstage := ⟨first, le_rfl, hle⟩;
    let jl : Jstage := ⟨last, hle, le_rfl⟩;
    ∀ (gamma : (j : Jstage) → ℝ → (H.stage j.val).Carrier) (lo hi : Jstage → ℝ),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      hi jf < v →
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 (lo jl) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      H.regularizedExtendedAction first last T Bfloor 0 v gamma =
        H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) →
    ∀ (W : (i : Eevent) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (FC : (i : Eevent) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (DO : Jstage → Analysis.TimeInterval.RealTimeInterval) (DS : Eevent → Analysis.TimeInterval.RealTimeInterval) (DT : Analysis.TimeInterval.RealTimeInterval)
      (SO : (j : Jstage) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier))
      (SS : (i : Eevent) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => z.val.val))
      (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => FC i z.val))
      {N : ℕ} (j : Fin (N + 1) ≃ Jstage) (e : Fin N ≃ Eevent)
      (s : Fin (2 * N + 3) → ℝ) (_hs : StrictMono s)
      (_hslo : ∀ k, s (interleavedPieceEquiv N (.inl k)).castSucc = lo (j k))
      (_hshi : ∀ k, s (interleavedPieceEquiv N (.inl k)).succ = hi (j k))
      (_hsnew : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).castSucc = hi (jn (e k)))
      (_hsold : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).succ = lo (jo (e k)))
      (_hstail : s (Fin.last (2 * N + 1)).castSucc = hi jf)
      (_hsv : s (Fin.last (2 * N + 2)) = v)
      (alphaO : (x : Jstage) → ℝ → (H.stage x.val).Carrier)
      (alphaS : (i : Eevent) → ℝ → W i) (alphaT : ℝ → (H.stage first).Carrier),
    let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1);
    let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k));
    let S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k) :=
      Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST));
    let alpha0 : (k : Tag) → ℝ → M0 k :=
      Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT));
    let Q := interleavedPieceEquiv N;
    let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i);
    let S : (i : Fin (2 * N + 2)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
      fun i => S0 (Q.symm i);
    let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i);
    let a : Fin (2 * N + 2) → ℝ := fun i => s i.castSucc;
    let b : Fin (2 * N + 2) → ℝ := fun i => s i.succ;
    ∀ (f : (i : Fin (2 * N + 2)) → P × ℝ → M i)
      (_hf : ∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (f i))
      (_hgeoO : ∀ x, IsLRegularizedGeodesicOn (SO x) (DO x) T (alphaO x) (Icc (lo x) (hi x)))
      (_hgeoS : ∀ i, IsLRegularizedGeodesicOn (SS i) (DS i) T (alphaS i) (Icc (hi (jn i)) (lo (jo i))))
      (_hgeoT : IsLRegularizedGeodesicOn ST DT T alphaT (Icc (hi jf) v))
      (_hcenter : ∀ i r, r ∈ Icc (a i) (b i) →
        (fun t => f i (0, t)) =ᶠ[nhds r] alpha i)
      (Phi : (i : Fin (2 * N + 1)) →
        PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M i.castSucc) (M i.succ) ∞)
      (_hmetric : ∀ (i : Fin (2 * N + 1)) (x : M i.castSucc), x ∈ (Phi i).source →
        ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((S i.castSucc).metric (T - (b i.castSucc) ^ (2 : ℕ))).inner x V W =
          ((S i.succ).metric (T - (a i.succ) ^ (2 : ℕ))).inner (Phi i x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x V)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x W))
      (_hjoin : ∀ z i, f i.castSucc (z, b i.castSucc) ∈ (Phi i).source ∧
        Phi i (f i.castSucc (z, b i.castSucc)) = f i.succ (z, a i.succ))
      (_hvelocity : ∀ i : Fin (2 * N + 1),
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
          (alpha i.castSucc (b i.castSucc))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.castSucc) (b i.castSucc)) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.succ) (a i.succ))
      (_hfirst : ∀ z, f 0 (z, a 0) = alpha 0 (a 0)),
    let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f;
    let ordinary : (x : Jstage) → P × ℝ → (H.stage x.val).Carrier :=
      (Equiv.piCongrLeft' (fun x : Jstage => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
        (fun k => g (.inl k));
    let survivor : (i : Eevent) → P × ℝ → W i :=
      (Equiv.piCongrLeft' (fun i : Eevent => P × ℝ → W i) e.symm).symm
        (fun k => g (.inr (.inl k)));
    let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0));
      (∀ j, IsSolutionOn (SO j) (DO j)) → (∀ i, IsSolutionOn (SS i) (DS i)) → IsSolutionOn ST DT →
      (∀ j t, (SO j).metric t = H.stageMetric j.val t) →
      (∀ t, ST.metric t = H.stageMetric first t) →
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (FC i z.val)) →
      (∀ i, ∀ r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.castSucc (T - r ^ (2 : ℕ)))
            (fun z : W i => z.val.val) (hold i)) →
      (∀ i, ∀ r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.succ (T - r ^ (2 : ℕ)))
            (fun z : W i => FC i z.val) (hnew i)) →
    ∀ (V : Set P), IsOpen V → (0 : P) ∈ V →
    ∀ (KO : Jstage → Set ℝ) (KS : Eevent → Set ℝ) (KT : Set ℝ),
      (∀ j, IsOpen (KO j) ∧ IsPreconnected (KO j) ∧ lo j ∈ KO j ∧ hi j ∈ KO j) →
      (∀ i, IsOpen (KS i) ∧ IsPreconnected (KS i) ∧ hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i) →
      IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT →
      (∀ j r, r ∈ KO j → T - r ^ (2 : ℕ) ∈ (DO j).regular) →
      (∀ i r, r ∈ KS i → T - r ^ (2 : ℕ) ∈ (DS i).regular) →
      (∀ r ∈ KT, T - r ^ (2 : ℕ) ∈ DT.regular) →
      (∀ z ∈ V, ordinary jl (z, lo jl) = gamma jl (lo jl)) →
      (∀ z ∈ V, ∀ i, ordinary (jo i) (z, lo (jo i)) =
        (survivor i (z, lo (jo i))).val.val) →
      (∀ z ∈ V, ∀ i, ordinary (jn i) (z, hi (jn i)) =
        FC i (survivor i (z, hi (jn i))).val) →
      (∀ z ∈ V, ordinary jf (z, hi jf) = tail (z, hi jf)) →
      (∀ j, EqOn (fun r => ordinary j (0, r)) (gamma j) (Icc (lo j) (hi j))) →
      (∀ i, EqOn (fun r => (survivor i (0, r)).val.val) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)))) →
      (∀ i, EqOn (fun r => FC i (survivor i (0, r)).val) (gamma (jn i))
        (Icc (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)))) →
      EqOn (fun r => tail (0, r)) (gamma jf) (Icc (hi jf) v) →
    ∀ (Bframe : P ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      (fun z => tail (z, v)) =ᶠ[nhds (0 : P)]
        (fun z => expMap (ST.metric (T - v ^ (2 : ℕ))) (gamma jf v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z)) →
    ∀ {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (basis : Module.Basis Idx ℝ P),
      (∀ i j, (ST.metric (T - v ^ (2 : ℕ))).inner (gamma jf v)
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis i))
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis j)) =
          if i = j then 1 else 0) →
    let action : P × ℝ → ℝ := fun z =>
      H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
      (∑ j : Jstage, lRegularizedAction (SO j) T (fun r => ordinary j (z.1, r)) (lo j) (hi j)) +
      (∑ i : Eevent, lRegularizedAction (SS i) T (fun r => survivor i (z.1, r))
        (hi (jn i)) (lo (jo i))) +
      lRegularizedAction ST T (fun r => tail (z.1, r)) (hi jf) z.2;
    ∃ (Jclock : Set ℝ) (U : Set ((H.stage first).Carrier × ℝ))
      (psi : (H.stage first).Carrier × ℝ → P) (F : (H.stage first).Carrier × ℝ → ℝ),
      (IsOpen Jclock ∧ v ∈ Jclock ∧ Jclock ⊆ KT ∧
      (∀ w ∈ Jclock, 0 < w ∧ hi jf < w ∧ T - w ^ (2 : ℕ) ∈ H.stageDomain first) ∧
      ContDiffOn ℝ 2 action (V ×ˢ KT) ∧
      IsOpen U ∧ (gamma jf v, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) 2 psi U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      psi (gamma jf v, v) = 0 ∧
      F (gamma jf v, v) = ∑ j : Jstage, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) ∧
      H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) =
        (F (gamma jf v, v) : WithTop ℝ) ∧
      ∀ x ∈ U, psi x ∈ V ∧ x.2 ∈ Jclock ∧
        tail (psi x, x.2) = x.1 ∧ F x = action (psi x, x.2) ∧
        H.regularizedCost first last hle T Bfloor 0 x.2 (gamma jl 0) x.1 ≤
          (F x : WithTop ℝ)) ∧
      (∀ z w, action (z, w) =
        H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
          finiteJointAction S T f a b (z, w)) ∧
    let gphys := ST.metric (T - v ^ (2 : ℕ))
    let q := gamma jf v
    let velocity : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
      show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v
    let clock := 2 * v ^ (2 : ℕ) * ST.scalar (T - v ^ (2 : ℕ)) q -
      (1 / 2 : ℝ) * gphys.inner q velocity velocity
    HasMFDerivAt (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (q, v)
      ((gphys.inner q velocity).comp (ContinuousLinearMap.fst ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) +
        clock • ContinuousLinearMap.snd ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) ∧
    gradientFun gphys (fun y => F (y, v)) q = velocity ∧
    HasDerivAt (fun w => F (q, w)) clock v ∧
    (∀ ξ : P, abstractHessian gphys (fun y => F (y, v)) q
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ) =
        2 * ∑ i : Fin (2 * N + 2), lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0) (a i) (b i)) ∧
    laplacian (leviCivitaConnection gphys) gphys (fun y => F (y, v)) q =
      2 * ∑ i : Fin (2 * N + 2), ∑ k : Idx,
        lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0) (a i) (b i) ∧
    (∀ ξ : P, (fun u : ℝ => F (expMap gphys q (u • (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ)), v))
      =ᶠ[nhds 0] (fun u => H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
        finiteJointAction S T f a b (u • ξ, v))) := by
  classical
  intro Jstage Eevent jo jn jf jl gamma lo hi hbounds hiv hprefixAC hInt hattain
    W FC DO DS DT SO SS ST hold hnew N j e s hs hslo hshi hsnew hsold
    hstail hsv alphaO alphaS alphaT Tag M0 S0 alpha0 Q M S alpha a b
    f hf hgeoO hgeoS hgeoT hcenter Phi hmetric hjoin hvelocity hfirst g ordinary survivor tail
    hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
    V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
    hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail
    Bframe hexp Idx _ _ basis hON action
  let D0 : Tag → Analysis.TimeInterval.RealTimeInterval := Sum.elim (fun k => DO (j k))
    (Sum.elim (fun k => DS (e k)) (fun _ => DT))
  let D : Fin (2 * N + 2) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (Q.symm i)
  have hfamily (i : Fin (2 * N + 2)) : f i = g (Q.symm i) :=
    (Equiv.piCongrLeft'_symm_apply_apply (fun k => P × ℝ → M0 k) Q f i).symm
  have hOrdinary (k : Fin (N + 1)) : ordinary (j k) = g (.inl k) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hSurvivor (k : Fin N) : survivor (e k) = g (.inr (.inl k)) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have htailQ : Q (.inr (.inr 0)) = Fin.last (2 * N + 1) :=
    (interleavedPieceEquiv_values N).2.2
  have htailIndex : Q.symm (Fin.last (2 * N + 1)) = (.inr (.inr 0) : Tag) := by
    rw [← htailQ]
    exact Q.symm_apply_apply _
  have hbLast : b (Fin.last (2 * N + 1)) = v := hsv
  obtain ⟨hS, _hSOeq, _hSSeq, _hSTeq, hmap⟩ :=
    H.interleaved_flow_joint_families (P := P) first last j e (fun k => W (e k))
      (fun k => DO (j k)) (fun k => DS (e k)) DT (fun k => SO (j k))
      (fun k => SS (e k)) ST (fun k => hSO (j k)) (fun k => hSS (e k)) hST
      (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s
  obtain ⟨_hmap, hSmooth, _hCenters, hSplit⟩ := hmap f
  have hOrd : ∀ x, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (ordinary x) := by
    intro x
    obtain ⟨k, rfl⟩ := j.surjective x
    rw [hOrdinary]
    exact (hSmooth hf).1 k
  have hSurv : ∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (survivor i) := by
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hSurvivor]
    exact (hSmooth hf).2.1 k
  have hTail : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 tail :=
    (hSmooth hf).2.2
  have hAction (z : P) (w : ℝ) : action (z, w) =
      H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
        finiteJointAction S T f a b (z, w) := by
    have hOrdSum :
        (∑ x : Jstage, lRegularizedAction (SO x) T (fun r => ordinary x (z, r)) (lo x) (hi x)) =
        ∑ k : Fin (N + 1), lRegularizedAction (SO (j k)) T
          (fun r => g (.inl k) (z, r)) (lo (j k)) (hi (j k)) := by
      rw [← j.sum_comp (fun x => lRegularizedAction (SO x) T
        (fun r => ordinary x (z, r)) (lo x) (hi x))]
      simp only [hOrdinary]
    have hSurvSum :
        (∑ i : Eevent, lRegularizedAction (SS i) T (fun r => survivor i (z, r))
          (hi (jn i)) (lo (jo i))) =
        ∑ k : Fin N, lRegularizedAction (SS (e k)) T
          (fun r => g (.inr (.inl k)) (z, r)) (hi (jn (e k))) (lo (jo (e k))) := by
      rw [← e.sum_comp (fun i => lRegularizedAction (SS i) T
        (fun r => survivor i (z, r)) (hi (jn i)) (lo (jo i)))]
      simp only [hSurvivor]
    have hSplit' := hSplit z w
    change finiteJointAction S T f a b (z, w) = _ at hSplit'
    simp only [hslo, hshi, hsnew, hsold] at hSplit'
    have htailLower : s (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 3)) = hi jf := hstail
    simp only [htailLower] at hSplit'
    dsimp only [action]
    rw [hOrdSum, hSurvSum, hSplit']
    simp only [add_assoc]
    rfl
  obtain ⟨Jclock, U, psi, F, hsupport⟩ :=
    H.exists_smooth_collar_cost_support first last hle hv hupper hpast Bfloor hscalar
      gamma lo hi hbounds hiv hprefixAC hInt hattain W FC DO DS DT SO SS ST hold hnew
      ordinary survivor tail hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
      hOrd hSurv hTail V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
      hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail Bframe hexp
  refine ⟨Jclock, U, psi, F, hsupport, hAction, ?_⟩
  rcases hsupport with ⟨_hJ, _hvJ, hJKT, _hJdomain, _hActionC2,
    hU, hqU, hpsi, hF, hpsi0, _hcontact, _hcostContact, hdata⟩
  have hS0 (k : Tag) : IsSolutionOn (S0 k) (D0 k) :=
    (Q.symm_apply_apply k) ▸ hS (Q k)
  have hgeoTag (k : Tag) : IsLRegularizedGeodesicOn (S0 k) (D0 k) T (alpha0 k)
      (Icc (s (Q k).castSucc) (s (Q k).succ)) := by
    rcases k with k | (k | k)
    · have h := hgeoO (j k)
      rw [← hslo k, ← hshi k] at h
      exact h
    · have h := hgeoS (e k)
      rw [← hsnew k, ← hsold k] at h
      exact h
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      have e1 : s (Q (.inr (.inr 0))).castSucc = hi jf := by
        rw [htailQ]
        exact hstail
      have e2 : s (Q (.inr (.inr 0))).succ = v := by
        rw [htailQ]
        exact hsv
      rw [e1, e2]
      exact hgeoT
  have hgeoAlpha (i : Fin (2 * N + 2)) :
      IsLRegularizedGeodesicOn (S i) (D i) T (alpha i) (Icc (a i) (b i)) := by
    simpa only [Q.apply_symm_apply] using hgeoTag (Q.symm i)
  have hab (i : Fin (2 * N + 2)) : a i < b i := hs i.castSucc_lt_succ
  have hgeo (i : Fin (2 * N + 2)) :
      IsLRegularizedGeodesicOn (S i) (D i) T (fun r => f i (0, r)) (uIcc (a i) (b i)) := by
    rw [uIcc_of_le (hab i).le]
    exact (hgeoAlpha i).congr_of_eventuallyEq (hcenter i)
  have hpoint (i : Fin (2 * N + 2)) (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
      f i (0, r) = alpha i r := (hcenter i r hr).self_of_nhds
  have hvel (i : Fin (2 * N + 2)) (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun t => f i (0, t)) r =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i) r := by
    unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [(hcenter i r hr).mfderiv_eq]
    rfl
  have hvelocityF (i : Fin (2 * N + 1)) :
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
        (f i.castSucc (0, b i.castSucc))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => f i.castSucc (0, r)) (b i.castSucc)) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => f i.succ (0, r)) (a i.succ) := by
    rw [hpoint i.castSucc _ ⟨(hab i.castSucc).le, le_rfl⟩,
      hvel i.castSucc _ ⟨(hab i.castSucc).le, le_rfl⟩,
      hvel i.succ _ ⟨le_rfl, (hab i.succ).le⟩]
    exact hvelocity i
  let K0 : Tag → Set ℝ := Sum.elim (fun k => KO (j k))
    (Sum.elim (fun k => KS (e k)) (fun _ => KT))
  let K : Fin (2 * N + 2) → Set ℝ := fun i => K0 (Q.symm i)
  have hK0 (k : Tag) : IsOpen (K0 k) ∧ IsPreconnected (K0 k) ∧
      s (Q k).castSucc ∈ K0 k ∧ s (Q k).succ ∈ K0 k := by
    rcases k with k | (k | k)
    · have h := hKO (j k)
      rw [← hslo k, ← hshi k] at h
      exact h
    · have h := hKS (e k)
      rw [← hsnew k, ← hsold k] at h
      exact h
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      have e1 : s (Q (.inr (.inr 0))).castSucc = hi jf := by
        rw [htailQ]
        exact hstail
      have e2 : s (Q (.inr (.inr 0))).succ = v := by
        rw [htailQ]
        exact hsv
      have h := hKT
      rw [← e1, ← e2] at h
      exact h
  have hK (i : Fin (2 * N + 2)) : IsOpen (K i) := (hK0 (Q.symm i)).1
  have hKconn (i : Fin (2 * N + 2)) : IsPreconnected (K i) := (hK0 (Q.symm i)).2.1
  have ha (i : Fin (2 * N + 2)) : a i ∈ K i := by
    simpa only [Q.apply_symm_apply] using (hK0 (Q.symm i)).2.2.1
  have hb (i : Fin (2 * N + 2)) : b i ∈ K i := by
    simpa only [Q.apply_symm_apply] using (hK0 (Q.symm i)).2.2.2
  have hreg0 (k : Tag) (r : ℝ) (hr : r ∈ K0 k) : T - r ^ 2 ∈ (D0 k).regular := by
    rcases k with k | (k | k)
    · exact hregO (j k) r hr
    · exact hregS (e k) r hr
    · exact hregT r hr
  have hreg (i : Fin (2 * N + 2)) (r : ℝ) (hr : r ∈ K i) :
      T - r ^ 2 ∈ (D i).regular := hreg0 (Q.symm i) r hr
  have hKLast : K (Fin.last (2 * N + 1)) = KT := by
    dsimp only [K]
    rw [htailIndex]
    rfl
  have hexp' : (fun z => g (.inr (.inr 0)) (z, b (Fin.last (2 * N + 1)))) =ᶠ[𝓝 (0 : P)]
      (fun z => expMap ((S0 (.inr (.inr 0))).metric
          (T - (b (Fin.last (2 * N + 1))) ^ 2)) (gamma jf v)
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z)) := by
    rw [hbLast]
    exact hexp
  have hON' : ∀ i j,
      ((S0 (.inr (.inr 0))).metric (T - (b (Fin.last (2 * N + 1))) ^ 2)).inner
        (gamma jf v) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis i))
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis j)) =
          if i = j then 1 else 0 := by
    rw [hbLast]
    exact hON
  have hqU' : (gamma jf v, b (Fin.last (2 * N + 1))) ∈ U := by
    simpa only [hbLast] using hqU
  have hpsi0' : psi (gamma jf v, b (Fin.last (2 * N + 1))) = 0 := by
    simpa only [hbLast] using hpsi0
  have hdata' : ∀ x ∈ U, psi x ∈ V ∧ x.2 ∈ K (Fin.last (2 * N + 1)) ∧
      g (.inr (.inr 0)) (psi x, x.2) = x.1 ∧
      F x = H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
        finiteJointAction S T f a b (psi x, x.2) := by
    intro x hx
    obtain ⟨hz, hw, he, hA, _hcost⟩ := hdata x hx
    refine ⟨hz, ?_, he, hA.trans (hAction (psi x) x.2)⟩
    rw [hKLast]
    exact hJKT hw
  have hjets := endpoint_branch_jets_of_reindex D0 S0 hS0 T Q.symm
    (.inr (.inr 0)) htailIndex f g hfamily hf a b hgeo Phi hmetric
    (Filter.Eventually.of_forall hjoin) hvelocityF (alpha 0 (a 0))
    (Filter.Eventually.of_forall hfirst) (H.stageRegularizedAction last T (gamma jl) 0 (lo jl))
    K hK hKconn ha hb hreg (gamma jf v) Bframe hexp' basis hON'
    hU hqU' hpsi hF hpsi0' hdata'
  exact hbLast ▸ hjets

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem smooth_collar_original_velocity_of_terminal_germ
    {P : Type uP} [Zero P]
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (gamma alphaT : ℝ → (H.stage first).Carrier)
    (tail : P × ℝ → (H.stage first).Carrier) (v : ℝ)
    (hvelocityT : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) gamma v)
    (hcenter : (fun r => tail (0, r)) =ᶠ[𝓝 v] alphaT) :
    DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) gamma v := by
  have heq : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v := by
    unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
    rw [hcenter.mfderiv_eq]
    rfl
  exact heq.trans hvelocityT

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uP

private theorem traceEnergy_sum_transport
    {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {f : B → ℝ} {g : A → ℝ} (h : ∀ a, f (e a) = g a) :
    (∑ b, f b) = ∑ a, g a :=
  (e.sum_comp f).symm.trans (Finset.sum_congr rfl (fun a _ => h a))

private theorem traceEnergy_icc_transport
    {q : Set ℝ → Prop} {a b c d : ℝ}
    (ha : a = c) (hb : b = d) (h : q (Icc c d)) : q (Icc a b) :=
  (congrArg₂ (fun x y : ℝ => q (Icc x y)) ha hb).mpr h

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_smooth_collar_cost_support_with_trace_energy
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first)) (Bfloor : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -Bfloor ≤ metricScalarAt (H.stageMetric j t) x) :
    let Jstage := H.StageInterval first last;
    let Eevent := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : Eevent) : Jstage := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : Eevent) : Jstage := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : Jstage := ⟨first, le_rfl, hle⟩;
    let jl : Jstage := ⟨last, hle, le_rfl⟩;
    ∀ (gamma : (j : Jstage) → ℝ → (H.stage j.val).Carrier) (lo hi : Jstage → ℝ),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      hi jf < v →
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 (lo jl) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      H.regularizedExtendedAction first last T Bfloor 0 v gamma =
        H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) →
    ∀ (W : (i : Eevent) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (FC : (i : Eevent) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (DO : Jstage → Analysis.TimeInterval.RealTimeInterval) (DS : Eevent → Analysis.TimeInterval.RealTimeInterval) (DT : Analysis.TimeInterval.RealTimeInterval)
      (SO : (j : Jstage) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier))
      (SS : (i : Eevent) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => z.val.val))
      (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => FC i z.val))
      {N : ℕ} (j : Fin (N + 1) ≃ Jstage) (e : Fin N ≃ Eevent)
      (s : Fin (2 * N + 3) → ℝ) (_hs : StrictMono s)
      (_hslo : ∀ k, s (interleavedPieceEquiv N (.inl k)).castSucc = lo (j k))
      (_hshi : ∀ k, s (interleavedPieceEquiv N (.inl k)).succ = hi (j k))
      (_hsnew : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).castSucc = hi (jn (e k)))
      (_hsold : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).succ = lo (jo (e k)))
      (_hstail : s (Fin.last (2 * N + 1)).castSucc = hi jf)
      (_hsv : s (Fin.last (2 * N + 2)) = v)
      (alphaO : (x : Jstage) → ℝ → (H.stage x.val).Carrier)
      (alphaS : (i : Eevent) → ℝ → W i) (alphaT : ℝ → (H.stage first).Carrier),
    let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1);
    let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k));
    let D0 : Tag → Analysis.TimeInterval.RealTimeInterval := Sum.elim (fun k => DO (j k))
      (Sum.elim (fun k => DS (e k)) (fun _ => DT));
    let S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k) :=
      Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST));
    let alpha0 : (k : Tag) → ℝ → M0 k :=
      Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT));
    let Q := interleavedPieceEquiv N;
    let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i);
    let D : Fin (2 * N + 2) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (Q.symm i);
    let S : (i : Fin (2 * N + 2)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
      fun i => S0 (Q.symm i);
    let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i);
    let a : Fin (2 * N + 2) → ℝ := fun i => s i.castSucc;
    let b : Fin (2 * N + 2) → ℝ := fun i => s i.succ;
    ∀ (f : (i : Fin (2 * N + 2)) → P × ℝ → M i)
      (_hf : ∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (f i))
      (_hgeoO : ∀ x, IsLRegularizedGeodesicOn (SO x) (DO x) T (alphaO x) (Icc (lo x) (hi x)))
      (_hgeoS : ∀ i, IsLRegularizedGeodesicOn (SS i) (DS i) T (alphaS i) (Icc (hi (jn i)) (lo (jo i))))
      (_hgeoT : IsLRegularizedGeodesicOn ST DT T alphaT (Icc (hi jf) v))
      (_hcenter : ∀ i r, r ∈ Icc (a i) (b i) → (fun t => f i (0, t)) =ᶠ[nhds r] alpha i)
      (Phi : (i : Fin (2 * N + 1)) →
        PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M i.castSucc) (M i.succ) ∞)
      (_hmetric : ∀ (i : Fin (2 * N + 1)) (x : M i.castSucc), x ∈ (Phi i).source →
        ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((S i.castSucc).metric (T - (b i.castSucc) ^ (2 : ℕ))).inner x V W =
          ((S i.succ).metric (T - (a i.succ) ^ (2 : ℕ))).inner (Phi i x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x V)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x W))
      (_hjoin : ∀ z i, f i.castSucc (z, b i.castSucc) ∈ (Phi i).source ∧
        Phi i (f i.castSucc (z, b i.castSucc)) = f i.succ (z, a i.succ))
      (_hvelocity : ∀ i : Fin (2 * N + 1),
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
          (alpha i.castSucc (b i.castSucc))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.castSucc) (b i.castSucc)) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.succ) (a i.succ))
      (_hfirst : ∀ z, f 0 (z, a 0) = alpha 0 (a 0)),
    let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f;
    let ordinary : (x : Jstage) → P × ℝ → (H.stage x.val).Carrier :=
      (Equiv.piCongrLeft' (fun x : Jstage => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
        (fun k => g (.inl k));
    let survivor : (i : Eevent) → P × ℝ → W i :=
      (Equiv.piCongrLeft' (fun i : Eevent => P × ℝ → W i) e.symm).symm
        (fun k => g (.inr (.inl k)));
    let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0));
      (∀ j, IsSolutionOn (SO j) (DO j)) → (∀ i, IsSolutionOn (SS i) (DS i)) → IsSolutionOn ST DT →
      (∀ j t, (SO j).metric t = H.stageMetric j.val t) →
      (∀ t, ST.metric t = H.stageMetric first t) →
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (FC i z.val)) →
      (∀ i, ∀ r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.castSucc (T - r ^ (2 : ℕ)))
            (fun z : W i => z.val.val) (hold i)) →
      (∀ i, ∀ r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.succ (T - r ^ (2 : ℕ)))
            (fun z : W i => FC i z.val) (hnew i)) →
    ∀ (V : Set P), IsOpen V → (0 : P) ∈ V →
    ∀ (KO : Jstage → Set ℝ) (KS : Eevent → Set ℝ) (KT : Set ℝ),
      (∀ j, IsOpen (KO j) ∧ IsPreconnected (KO j) ∧ lo j ∈ KO j ∧ hi j ∈ KO j) →
      (∀ i, IsOpen (KS i) ∧ IsPreconnected (KS i) ∧ hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i) →
      IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT →
      (∀ j r, r ∈ KO j → T - r ^ (2 : ℕ) ∈ (DO j).regular) →
      (∀ i r, r ∈ KS i → T - r ^ (2 : ℕ) ∈ (DS i).regular) →
      (∀ r ∈ KT, T - r ^ (2 : ℕ) ∈ DT.regular) →
      (∀ z ∈ V, ordinary jl (z, lo jl) = gamma jl (lo jl)) →
      (∀ z ∈ V, ∀ i, ordinary (jo i) (z, lo (jo i)) =
        (survivor i (z, lo (jo i))).val.val) →
      (∀ z ∈ V, ∀ i, ordinary (jn i) (z, hi (jn i)) =
        FC i (survivor i (z, hi (jn i))).val) →
      (∀ z ∈ V, ordinary jf (z, hi jf) = tail (z, hi jf)) →
      (∀ j, EqOn (fun r => ordinary j (0, r)) (gamma j) (Icc (lo j) (hi j))) →
      (∀ i, EqOn (fun r => (survivor i (0, r)).val.val) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)))) →
      (∀ i, EqOn (fun r => FC i (survivor i (0, r)).val) (gamma (jn i))
        (Icc (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)))) →
      EqOn (fun r => tail (0, r)) (gamma jf) (Icc (hi jf) v) →
    ∀ (Bframe : P ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      (fun z => tail (z, v)) =ᶠ[nhds (0 : P)]
        (fun z => expMap (ST.metric (T - v ^ (2 : ℕ))) (gamma jf v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z)) →
    ∀ (basis : Module.Basis (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ℝ P),
      (∀ i j, (ST.metric (T - v ^ (2 : ℕ))).inner (gamma jf v)
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis i))
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis j)) =
          if i = j then 1 else 0) →
    ∀ (_haCut : 0 < s 0)
      (_hupperCut : T - (s 0) ^ (2 : ℕ) ∈ Icc (H.time last) (H.stageEndTime last))
      (_hloCut : lo jl = s 0)
      (_hboundsCut : ∀ x, H.regularizedStageStart T (s 0) x.val ≤ lo x ∧
        lo x ≤ hi x ∧ hi x ≤ H.regularizedStageEnd T v x.val)
      (Pframe : (i : Fin (2 * N + 2)) → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) →
        ∀ r, TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha i r))
      (_hLag : ∀ i, ContinuousOn (lRegularizedLagrangian (S i) T (alpha i))
        (Icc (a i) (b i)))
      (_hHam : ∀ i, IntervalIntegrable (lHamSq (S i) T (alpha i)) volume (a i) (b i))
      (_hregFrame : ∀ i, ∀ r ∈ Icc (a i) (b i), T - r ^ (2 : ℕ) ∈ (D i).regular)
      (_halphaFrame : ∀ i, ∀ r ∈ Icc (a i) (b i),
        MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha i) r)
      (_hP : ∀ i k r, r ∈ Icc (a i) (b i) →
        DifferentiableAt ℝ (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.chartRepAt
          (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i) (Pframe i k) r) r)
      (_hDP : ∀ i k, IsLAdapted (S i) T (alpha i) (Pframe i k) (Icc (a i) (b i)))
      (_hONframe : ∀ i k l,
        ((S i).metric (T - (b i) ^ (2 : ℕ))).inner (alpha i (b i))
          (Pframe i k (b i)) (Pframe i l (b i)) = if k = l then 1 else 0)
      (_hindexInt : ∀ i k, IntervalIntegrable
        (lRegularizedIndexIntegrand (S i) T (alpha i)
          (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)))
          volume (a i) (b i))
      (_hscalarJoin : ∀ i : Fin (2 * N + 1),
        (S i.castSucc).scalar (T - (b i.castSucc) ^ (2 : ℕ)) (alpha i.castSucc (b i.castSucc)) =
          (S i.succ).scalar (T - (a i.succ) ^ (2 : ℕ)) (alpha i.succ (a i.succ)))
      (_hlagJoin : ∀ i : Fin (2 * N + 1),
        lRegularizedLagrangian (S i.castSucc) T (alpha i.castSucc) (b i.castSucc) =
          lRegularizedLagrangian (S i.succ) T (alpha i.succ) (a i.succ))
      (_hfield : ∀ i k r, r ∈ Icc (a i) (b i) →
        Filter.EventuallyEq (β := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (nhds r)
          (fun t => (mfderiv 𝓘(ℝ, P) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => f i (z, t)) 0
            (basis k) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (fun t => (SMul.smul ((t - s 0) / (v - s 0)) (Pframe i k t : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)))
      (_hvelocityT : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v),
    let action : P × ℝ → ℝ := fun z =>
      H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
      (∑ j : Jstage, lRegularizedAction (SO j) T (fun r => ordinary j (z.1, r)) (lo j) (hi j)) +
      (∑ i : Eevent, lRegularizedAction (SS i) T (fun r => survivor i (z.1, r))
        (hi (jn i)) (lo (jo i))) +
      lRegularizedAction ST T (fun r => tail (z.1, r)) (hi jf) z.2;
    ∃ (Jclock : Set ℝ) (U : Set ((H.stage first).Carrier × ℝ))
      (psi : (H.stage first).Carrier × ℝ → P) (F : (H.stage first).Carrier × ℝ → ℝ),
      (IsOpen Jclock ∧ v ∈ Jclock ∧ Jclock ⊆ KT ∧
      (∀ w ∈ Jclock, 0 < w ∧ hi jf < w ∧ T - w ^ (2 : ℕ) ∈ H.stageDomain first) ∧
      ContDiffOn ℝ 2 action (V ×ˢ KT) ∧
      IsOpen U ∧ (gamma jf v, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) 2 psi U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      psi (gamma jf v, v) = 0 ∧
      F (gamma jf v, v) = ∑ j : Jstage, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) ∧
      H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) =
        (F (gamma jf v, v) : WithTop ℝ) ∧
      ∀ x ∈ U, psi x ∈ V ∧ x.2 ∈ Jclock ∧
        tail (psi x, x.2) = x.1 ∧ F x = action (psi x, x.2) ∧
        H.regularizedCost first last hle T Bfloor 0 x.2 (gamma jl 0) x.1 ≤
          (F x : WithTop ℝ)) ∧
      (∀ z w, action (z, w) =
        H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
          finiteJointAction S T f a b (z, w)) ∧
    let gphys := ST.metric (T - v ^ (2 : ℕ))
    let q := gamma jf v
    let velocity : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q :=
      show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v
    let clock := (2 : ℝ) * v ^ (2 : ℕ) * ST.scalar (T - v ^ (2 : ℕ)) q -
      (1 / 2 : ℝ) * gphys.inner q velocity velocity
    HasMFDerivAt (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (q, v)
      ((gphys.inner q velocity).comp (ContinuousLinearMap.fst ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) +
        clock • ContinuousLinearMap.snd ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ℝ) ∧
    gradientFun gphys (fun y => F (y, v)) q = velocity ∧
    HasDerivAt (fun w => F (q, w)) clock v ∧
    (∀ ξ : P, abstractHessian gphys (fun y => F (y, v)) q
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ) =
        2 * ∑ i : Fin (2 * N + 2), lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • ξ, r)) 0) (a i) (b i)) ∧
    laplacian (leviCivitaConnection gphys) gphys (fun y => F (y, v)) q =
      2 * ∑ i : Fin (2 * N + 2), ∑ k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
        lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0) (a i) (b i) ∧
    (∀ ξ : P, (fun u : ℝ => F (expMap gphys q (u • (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q from Bframe ξ)), v))
      =ᶠ[nhds 0] (fun u => H.stageRegularizedAction last T (gamma jl) 0 (lo jl) + finiteJointAction S T f a b (u • ξ, v))) ∧
    let gOriginal := H.stageMetric first (T - v ^ (2 : ℕ))
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v
    let Woriginal := ∑ x : Jstage,
      ∫ r in H.regularizedStageStart T (s 0) x.val..H.regularizedStageEnd T v x.val,
        ((1 : ℝ) - (s 0) ^ (2 : ℕ) / r ^ (2 : ℕ)) * H.stageRegularizedLagrangian x.val T (gamma x) r
    laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q =
      3 / (v - s 0) - v * metricScalarAt gOriginal q -
        Woriginal / (2 * (v - s 0) ^ (2 : ℕ)) + gOriginal.inner q Vorig Vorig / (4 * v) := by
  classical
  intro Jstage Eevent jo jn jf jl gamma lo hi hbounds hiv hprefixAC hInt hattain
    W FC DO DS DT SO SS ST hold hnew N j e s hs hslo hshi hsnew hsold
    hstail hsv alphaO alphaS alphaT Tag M0 D0 S0 alpha0 Q M D S alpha a b
    f hf hgeoO hgeoS hgeoT hcenter Phi hmetric hjoin hvelocity hfirst g ordinary survivor tail
    hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
    V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
    hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail
    Bframe hexp basis hON haCut hupperCut hloCut hboundsCut Pframe hLag hHam
    hregFrame halphaFrame hP hDP hONframe hindexInt hscalarJoin hlagJoin hfield hvelocityT action
  have hjets0 :=
    H.exists_smooth_collar_cost_support_with_jets first last hle hv hupper hpast Bfloor hscalar
      gamma lo hi hbounds hiv hprefixAC hInt hattain W FC DO DS DT SO SS ST hold hnew
      j e s hs hslo hshi hsnew hsold hstail hsv alphaO alphaS alphaT
      f hf hgeoO hgeoS hgeoT hcenter Phi hmetric hjoin hvelocity hfirst
      hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
      V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
      hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail
      Bframe hexp basis hON
  obtain ⟨Jclock, U, psi, F, hjets⟩ := hjets0
  obtain ⟨hsupport, hAction, hFD, hgradient, hclock, hhessian, hlap, hray⟩ := hjets
  refine ⟨Jclock, U, psi, F, hsupport, hAction, hFD, hgradient, hclock, hhessian,
    hlap, hray, ?_⟩
  clear hsupport hAction hFD hgradient hclock hhessian hray
    hscalar hv hupper hprefixAC hattain hmetric hjoin hvelocity hfirst hcross
    hV h0 hKO hKT hregO hregT hfix hjoinOld hjoinNew hjoinTail hexp hON
  have hg (i : Fin (2 * N + 2)) : g (Q.symm i) = f i :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hOrdinary (k : Fin (N + 1)) : ordinary (j k) = g (.inl k) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hSurvivor (k : Fin N) : survivor (e k) = g (.inr (.inl k)) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have htailQ : Q (.inr (.inr 0)) = Fin.last (2 * N + 1) :=
    (interleavedPieceEquiv_values N).2.2
  have htailIndex : Q.symm (Fin.last (2 * N + 1)) = (.inr (.inr 0) : Tag) :=
    (congrArg Q.symm htailQ).symm.trans (Q.symm_apply_apply _)
  have hav : s 0 < v := by
    rw [← hsv]
    exact hs (by change 0 < 2 * N + 2; omega)
  have hab (i : Fin (2 * N + 2)) : a i < b i := hs i.castSucc_lt_succ
  have hjoint0 :=
    H.interleaved_flow_joint_families (P := P) first last j e (fun k => W (e k))
      (fun k => DO (j k)) (fun k => DS (e k)) DT (fun k => SO (j k))
      (fun k => SS (e k)) ST (fun k => hSO (j k)) (fun k => hSS (e k)) hST
      (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s
  obtain ⟨hS, _hSOeq, _hSSeq, _hSTeq, hmap⟩ := hjoint0
  obtain ⟨_hmap, hSmooth, hCenters, _hSplit⟩ := hmap f
  have hSurv (i : Eevent) :
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (survivor i) := by
    have hsurv : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8
        (survivor (e (e.symm i))) := by
      rw [hSurvivor]
      exact (hSmooth hf).2.1 (e.symm i)
    exact (congrArg (fun x : Eevent =>
      ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (survivor x))
      (e.apply_symm_apply i)).mp hsurv
  have hSurv1 (i : Eevent) :
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (fun r => survivor i (0, r)) :=
    ((hSurv i).comp (contMDiff_const.prodMk contMDiff_id)).of_le (by norm_num)
  have hclockS (i : Eevent) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      T - r ^ (2 : ℕ) ∈ (DS i).carrier :=
    (DS i).regular_subset (hregS i r
      ((hKS i).2.1.ordConnected.out (hKS i).2.2.1 (hKS i).2.2.2 hr))
  let weight : ℝ → ℝ := fun r => 1 - (s 0) ^ (2 : ℕ) / r ^ (2 : ℕ)
  have hweight : ContinuousOn weight (Icc (s 0) v) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt (haCut.trans_le hr.1))))
  have hOrdEq (x : Jstage) :
      EqOn (fun r => ordinary x (0, r)) (gamma x) (uIoo (lo x) (hi x)) := by
    rw [uIoo_of_le (hbounds x).2.1]
    exact (hcenterO x).mono Ioo_subset_Icc_self
  have hTailEq : EqOn (fun r => tail (0, r)) (gamma jf) (uIoo (hi jf) v) := by
    rw [uIoo_of_le hiv.le]
    exact hcenterTail.mono Ioo_subset_Icc_self
  have hphysical := H.sum_weighted_stage_action_eq_smooth_collar_action_of_physical_projections
    first last hle haCut.le hav.le hupperCut (H.mem_stageDomain_of_mem_Ioo hpast)
    lo hi gamma hboundsCut hloCut hInt weight hweight W FC DS SS hold hnew
    (fun i r => survivor i (0, r)) hSS hclockS hmetricOld hmetricNew hSurv1
    hcenterOld hcenterNew SO ST (fun x r => ordinary x (0, r))
    (fun r => tail (0, r)) (fun x r _ => hmetricO x (T - r ^ (2 : ℕ)))
    (fun r _ => hmetricT (T - r ^ (2 : ℕ))) hOrdEq hTailEq
  have hOrdSum :
      (∑ x : Jstage, ∫ r in lo x..hi x,
        weight r * lRegularizedLagrangian (SO x) T (fun t => ordinary x (0, t)) r) =
      ∑ k : Fin (N + 1), ∫ r in lo (j k)..hi (j k),
        weight r * lRegularizedLagrangian (SO (j k)) T (fun t => g (.inl k) (0, t)) r := by
    apply traceEnergy_sum_transport j
    intro k
    simp only [hOrdinary]
  have hSurvSum :
      (∑ i : Eevent, ∫ r in hi (jn i)..lo (jo i),
        weight r * lRegularizedLagrangian (SS i) T (fun t => survivor i (0, t)) r) =
      ∑ k : Fin N, ∫ r in hi (jn (e k))..lo (jo (e k)),
        weight r * lRegularizedLagrangian (SS (e k)) T
          (fun t => g (.inr (.inl k)) (0, t)) r := by
    apply traceEnergy_sum_transport e
    intro k
    simp only [hSurvivor]
  have hslo' : ∀ k, s (Q (.inl k)).castSucc = lo (j k) := hslo
  have hshi' : ∀ k, s (Q (.inl k)).succ = hi (j k) := hshi
  have hsnew' : ∀ k, s (Q (.inr (.inl k))).castSucc = hi (jn (e k)) := hsnew
  have hsold' : ∀ k, s (Q (.inr (.inl k))).succ = lo (jo (e k)) := hsold
  let Aweight : Tag → ℝ := fun k => ∫ r in (s (Q k).castSucc)..(s (Q k).succ),
    weight r * lRegularizedLagrangian (S0 k) T (fun t => g k (0, t)) r
  have hsum : (∑ i : Fin (2 * N + 2), ∫ r in (a i)..(b i),
      weight r * lRegularizedLagrangian (S i) T (fun t => f i (0, t)) r) =
        ∑ k : Tag, Aweight k := by
    symm
    apply traceEnergy_sum_transport Q.symm
    intro i
    simp only [Aweight, Q.apply_symm_apply, hg]
    rfl
  have hsplit := hsum.trans (Fintype.sum_sum_type Aweight)
  have hsplit' : (∑ i : Fin (2 * N + 2), ∫ r in (a i)..(b i),
      weight r * lRegularizedLagrangian (S i) T (fun t => f i (0, t)) r) =
      (∑ k : Fin (N + 1), ∫ r in lo (j k)..hi (j k),
        weight r * lRegularizedLagrangian (SO (j k)) T (fun t => g (.inl k) (0, t)) r) +
      (∑ k : Fin N, ∫ r in hi (jn (e k))..lo (jo (e k)),
        weight r * lRegularizedLagrangian (SS (e k)) T
          (fun t => g (.inr (.inl k)) (0, t)) r) +
      ∫ r in hi jf..v, weight r * lRegularizedLagrangian ST T (fun t => tail (0, t)) r := by
    have h := hsplit
    simp only [Aweight, Fintype.sum_sum_type, Fin.sum_univ_one, S0,
      hslo', hshi', hsnew', hsold', htailQ, hstail, Fin.succ_last, hsv, tail,
      ← add_assoc] at h ⊢
    exact h
  have hfiniteCenter : (∑ i : Fin (2 * N + 2), ∫ r in (a i)..(b i),
      weight r * lRegularizedLagrangian (S i) T (fun t => f i (0, t)) r) =
      ∑ i : Fin (2 * N + 2), ∫ r in (a i)..(b i),
        weight r * lRegularizedLagrangian (S i) T (alpha i) r := by
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (hab i).le] at hr
    have hpoint : f i (0, r) = alpha i r := (hcenter i r hr).self_of_nhds
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun t => f i (0, t)) r =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i) r := by
      unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [(hcenter i r hr).mfderiv_eq]
      rfl
    simp only [lRegularizedLagrangian, hvel]
    rw [hpoint]
    rfl
  have hWfinite : (∑ x : Jstage,
      ∫ r in H.regularizedStageStart T (s 0) x.val..H.regularizedStageEnd T v x.val,
        weight r * H.stageRegularizedLagrangian x.val T (gamma x) r) =
      ∑ i : Fin (2 * N + 2), ∫ r in (a i)..(b i),
        weight r * lRegularizedLagrangian (S i) T (alpha i) r := by
    rw [hOrdSum, hSurvSum] at hphysical
    exact hphysical.trans (hsplit'.symm.trans hfiniteCenter)
  have hgeoTag (k : Tag) : IsLRegularizedGeodesicOn (S0 k) (D0 k) T (alpha0 k)
      (Icc (s (Q k).castSucc) (s (Q k).succ)) := by
    rcases k with k | (k | k)
    · exact traceEnergy_icc_transport
        (q := fun A => IsLRegularizedGeodesicOn (SO (j k)) (DO (j k)) T (alphaO (j k)) A)
        (hslo' k) (hshi' k) (hgeoO (j k))
    · exact traceEnergy_icc_transport
        (q := fun A => IsLRegularizedGeodesicOn (SS (e k)) (DS (e k)) T (alphaS (e k)) A)
        (hsnew' k) (hsold' k) (hgeoS (e k))
    · have hk : k = 0 := Subsingleton.elim k 0
      subst k
      have e1 : s (Q (.inr (.inr 0))).castSucc = hi jf := by
        rw [htailQ]
        exact hstail
      have e2 : s (Q (.inr (.inr 0))).succ = v := by
        rw [htailQ, Fin.succ_last]
        exact hsv
      exact traceEnergy_icc_transport
        (q := fun A => IsLRegularizedGeodesicOn ST DT T alphaT A) e1 e2 hgeoT
  have hgeoAlpha (i : Fin (2 * N + 2)) :
      IsLRegularizedGeodesicOn (S i) (D i) T (alpha i) (Ioo (a i) (b i)) := by
    have hc : IsLRegularizedGeodesicOn (S i) (D i) T (alpha i) (Icc (a i) (b i)) := by
      simpa only [Q.apply_symm_apply] using hgeoTag (Q.symm i)
    exact fun r hr => hc r (Ioo_subset_Icc_self hr)
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have htrace := sum_lRegularizedIndex_parameter_rays_eq_energy S hS T alpha s
    hs.monotone haCut (by simpa only [hsv] using hav) Pframe hgeoAlpha hLag hHam
    hregFrame halphaFrame hP hDP hONframe (by simp only [hsv]; exact hindexInt)
    hscalarJoin hlagJoin f hf (fun k => basis k) hcenter
    (by simp only [hsv]; exact hfield)
  have htailData (k : Tag) (hk : k = .inr (.inr 0)) :
      (S0 k).scalar (T - v ^ (2 : ℕ)) (alpha0 k v) = ST.scalar (T - v ^ (2 : ℕ)) (alphaT v) ∧
      ((S0 k).metric (T - v ^ (2 : ℕ))).inner (alpha0 k v)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha0 k) v)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha0 k) v) =
      (ST.metric (T - v ^ (2 : ℕ))).inner (alphaT v)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v) := by
    subst k
    exact ⟨rfl, rfl⟩
  have htailScalar := (htailData _ htailIndex).1
  have htailSpeed := (htailData _ htailIndex).2
  have hTailGerm : (fun r => tail (0, r)) =ᶠ[nhds v] alphaT :=
    (hCenters hcenter).2.2 v (by
      change v ∈ Icc (s (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 3)))
        (s (Fin.last (2 * N + 2)))
      have hlo : s (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 3)) = hi jf := hstail
      rw [hlo, hsv]
      exact ⟨hiv.le, le_rfl⟩)
  have hAlphaEnd : alphaT v = gamma jf v :=
    hTailGerm.self_of_nhds.symm.trans (hcenterTail ⟨hiv.le, le_rfl⟩)
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hsv' : s (Fin.last (2 * N + 1 + 1)) = v := hsv
  simp only [hsv] at htrace
  rw [hsv'] at htrace
  have htailScalar' : (S (Fin.last (2 * N + 1))).scalar (T - v ^ (2 : ℕ))
      (alpha (Fin.last (2 * N + 1)) v) = ST.scalar (T - v ^ (2 : ℕ)) (alphaT v) :=
    (htailData _ htailIndex).1
  have htailSpeed' : ((S (Fin.last (2 * N + 1))).metric (T - v ^ (2 : ℕ))).inner
      (alpha (Fin.last (2 * N + 1)) v)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha (Fin.last (2 * N + 1))) v)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha (Fin.last (2 * N + 1))) v) =
      (ST.metric (T - v ^ (2 : ℕ))).inner (alphaT v)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v) :=
    (htailData _ htailIndex).2
  rw [htailScalar'] at htrace
  erw [htailSpeed'] at htrace
  rw [← hWfinite] at htrace
  have henergy :
      2 * ∑ i : Fin (2 * N + 2), ∑ k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
        lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0) (a i) (b i) =
      3 / (v - s 0) - v * metricScalarAt (H.stageMetric first (T - v ^ (2 : ℕ))) (gamma jf v) -
        (∑ x : Jstage,
          ∫ r in H.regularizedStageStart T (s 0) x.val..H.regularizedStageEnd T v x.val,
            (1 - (s 0) ^ (2 : ℕ) / r ^ (2 : ℕ)) *
              H.stageRegularizedLagrangian x.val T (gamma x) r) /
          (2 * (v - s 0) ^ (2 : ℕ)) +
        (H.stageMetric first (T - v ^ (2 : ℕ))).inner (gamma jf v)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v) / (4 * v) := by
    have h := htrace
    rw [hAlphaEnd] at h
    simp only [hdim, Nat.cast_ofNat, hvelocityT,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hmetricT, weight] at h
    exact h
  have hlapPhysical :
      laplacian (leviCivitaConnection (H.stageMetric first (T - v ^ (2 : ℕ))))
        (H.stageMetric first (T - v ^ (2 : ℕ))) (fun y => F (y, v)) (gamma jf v) =
      2 * ∑ i : Fin (2 * N + 2), ∑ k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
        lRegularizedIndex (S i) T (fun r => f i (0, r))
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0)
          (fun r => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun u => f i (u • basis k, r)) 0) (a i) (b i) := by
    simpa only [hmetricT] using hlap
  exact hlapPhysical.trans henergy

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uP

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_smooth_physical_collar_cost_support
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first)) (Bfloor : ℝ)
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -Bfloor ≤ metricScalarAt (H.stageMetric j t) x) :
    let Jstage := H.StageInterval first last;
    let Eevent := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : Eevent) : Jstage := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : Eevent) : Jstage := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : Jstage := ⟨first, le_rfl, hle⟩;
    let jl : Jstage := ⟨last, hle, le_rfl⟩;
    ∀ (gamma : (j : Jstage) → ℝ → (H.stage j.val).Carrier),
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) →
      H.regularizedExtendedAction first last T Bfloor 0 v gamma =
        H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) →
    ∀ {rho eta : ℝ}, 0 < rho → 0 < eta →
    let epsilon := eta / (2 * v);
    ∃ aCut : ℝ, 0 < aCut ∧ aCut < rho ∧ aCut < v ∧
      T - aCut ^ (2 : ℕ) ∈ Icc (H.time last) (H.stageEndTime last) ∧
    ∀ (lo hi : Jstage → ℝ),
      (∀ j, H.regularizedStageStart T 0 j.val ≤ lo j ∧ lo j ≤ hi j ∧
        hi j ≤ H.regularizedStageEnd T v j.val) →
      hi jf < v →
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 (lo jl) →
    ∀ (W : (i : Eevent) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (FC : (i : Eevent) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (DO : Jstage → Analysis.TimeInterval.RealTimeInterval) (DS : Eevent → Analysis.TimeInterval.RealTimeInterval) (DT : Analysis.TimeInterval.RealTimeInterval)
      (SO : (j : Jstage) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier))
      (SS : (i : Eevent) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => z.val.val))
      (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => FC i z.val))
      {N : ℕ} (j : Fin (N + 1) ≃ Jstage) (e : Fin N ≃ Eevent)
      (s : Fin (2 * N + 3) → ℝ) (_hs : StrictMono s) (_hsCut : s 0 = aCut)
      (_hslo : ∀ k, s (interleavedPieceEquiv N (.inl k)).castSucc = lo (j k))
      (_hshi : ∀ k, s (interleavedPieceEquiv N (.inl k)).succ = hi (j k))
      (_hsnew : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).castSucc = hi (jn (e k)))
      (_hsold : ∀ k, s (interleavedPieceEquiv N (.inr (.inl k))).succ = lo (jo (e k)))
      (_hstail : s (Fin.last (2 * N + 1)).castSucc = hi jf)
      (_hsv : s (Fin.last (2 * N + 2)) = v)
      (alphaO : (x : Jstage) → ℝ → (H.stage x.val).Carrier)
      (alphaS : (i : Eevent) → ℝ → W i) (alphaT : ℝ → (H.stage first).Carrier),
    let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1);
    let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k));
    let D0 : Tag → Analysis.TimeInterval.RealTimeInterval := Sum.elim (fun k => DO (j k))
      (Sum.elim (fun k => DS (e k)) (fun _ => DT));
    let S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k) :=
      Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST));
    let alpha0 : (k : Tag) → ℝ → M0 k :=
      Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT));
    let Q := interleavedPieceEquiv N;
    let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i);
    let D : Fin (2 * N + 2) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (Q.symm i);
    let S : (i : Fin (2 * N + 2)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
      fun i => S0 (Q.symm i);
    let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i);
    let a : Fin (2 * N + 2) → ℝ := fun i => s i.castSucc;
    let b : Fin (2 * N + 2) → ℝ := fun i => s i.succ;
    ∀ (f : (i : Fin (2 * N + 2)) → P × ℝ → M i)
      (_hf : ∀ i, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 8 (f i))
      (_hgeoO : ∀ x, IsLRegularizedGeodesicOn (SO x) (DO x) T (alphaO x) (Icc (lo x) (hi x)))
      (_hgeoS : ∀ i, IsLRegularizedGeodesicOn (SS i) (DS i) T (alphaS i) (Icc (hi (jn i)) (lo (jo i))))
      (_hgeoT : IsLRegularizedGeodesicOn ST DT T alphaT (Icc (hi jf) v))
      (_hcenter : ∀ i r, r ∈ Icc (a i) (b i) → (fun t => f i (0, t)) =ᶠ[nhds r] alpha i)
      (Phi : (i : Fin (2 * N + 1)) →
        PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M i.castSucc) (M i.succ) ∞)
      (_hmetric : ∀ (i : Fin (2 * N + 1)) (x : M i.castSucc), x ∈ (Phi i).source →
        ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((S i.castSucc).metric (T - (b i.castSucc) ^ (2 : ℕ))).inner x V W =
          ((S i.succ).metric (T - (a i.succ) ^ (2 : ℕ))).inner (Phi i x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x V)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x W))
      (_hjoin : ∀ z i, f i.castSucc (z, b i.castSucc) ∈ (Phi i).source ∧
        Phi i (f i.castSucc (z, b i.castSucc)) = f i.succ (z, a i.succ))
      (_hvelocity : ∀ i : Fin (2 * N + 1),
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
          (alpha i.castSucc (b i.castSucc))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.castSucc) (b i.castSucc)) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.succ) (a i.succ))
      (_hfirst : ∀ z, f 0 (z, a 0) = alpha 0 (a 0)),
    let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f;
    let ordinary : (x : Jstage) → P × ℝ → (H.stage x.val).Carrier :=
      (Equiv.piCongrLeft' (fun x : Jstage => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
        (fun k => g (.inl k));
    let survivor : (i : Eevent) → P × ℝ → W i :=
      (Equiv.piCongrLeft' (fun i : Eevent => P × ℝ → W i) e.symm).symm
        (fun k => g (.inr (.inl k)));
    let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0));
      (∀ j, IsSolutionOn (SO j) (DO j)) → (∀ i, IsSolutionOn (SS i) (DS i)) → IsSolutionOn ST DT →
      (∀ j t, (SO j).metric t = H.stageMetric j.val t) →
      (∀ t, ST.metric t = H.stageMetric first t) →
      (∀ i z, (H.event i.val).RegularCrossing (z : W i).val.val (FC i z.val)) →
      (∀ i, ∀ r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.castSucc (T - r ^ (2 : ℕ)))
            (fun z : W i => z.val.val) (hold i)) →
      (∀ i, ∀ r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)),
        (SS i).metric (T - r ^ (2 : ℕ)) =
          localPullMetric (H.stageMetric i.val.succ (T - r ^ (2 : ℕ)))
            (fun z : W i => FC i z.val) (hnew i)) →
    ∀ (V : Set P), IsOpen V → (0 : P) ∈ V →
    ∀ (KO : Jstage → Set ℝ) (KS : Eevent → Set ℝ) (KT : Set ℝ),
      (∀ j, IsOpen (KO j) ∧ IsPreconnected (KO j) ∧ lo j ∈ KO j ∧ hi j ∈ KO j) →
      (∀ i, IsOpen (KS i) ∧ IsPreconnected (KS i) ∧ hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i) →
      IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT →
      (∀ j r, r ∈ KO j → T - r ^ (2 : ℕ) ∈ (DO j).regular) →
      (∀ i r, r ∈ KS i → T - r ^ (2 : ℕ) ∈ (DS i).regular) →
      (∀ r ∈ KT, T - r ^ (2 : ℕ) ∈ DT.regular) →
      (∀ z ∈ V, ordinary jl (z, lo jl) = gamma jl (lo jl)) →
      (∀ z ∈ V, ∀ i, ordinary (jo i) (z, lo (jo i)) =
        (survivor i (z, lo (jo i))).val.val) →
      (∀ z ∈ V, ∀ i, ordinary (jn i) (z, hi (jn i)) =
        FC i (survivor i (z, hi (jn i))).val) →
      (∀ z ∈ V, ordinary jf (z, hi jf) = tail (z, hi jf)) →
      (∀ j, EqOn (fun r => ordinary j (0, r)) (gamma j) (Icc (lo j) (hi j))) →
      (∀ i, EqOn (fun r => (survivor i (0, r)).val.val) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (lo (jo i)))) →
      (∀ i, EqOn (fun r => FC i (survivor i (0, r)).val) (gamma (jn i))
        (Icc (hi (jn i)) (Real.sqrt (T - H.time i.val.succ)))) →
      EqOn (fun r => tail (0, r)) (gamma jf) (Icc (hi jf) v) →
    ∀ (Bframe : P ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      (fun z => tail (z, v)) =ᶠ[nhds (0 : P)]
        (fun z => expMap (ST.metric (T - v ^ (2 : ℕ))) (gamma jf v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z)) →
    ∀ (basis : Module.Basis (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ℝ P),
      (∀ i j, (ST.metric (T - v ^ (2 : ℕ))).inner (gamma jf v)
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis i))
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis j)) =
          if i = j then 1 else 0) →
    ∀ (_hloCut : lo jl = s 0)
      (_hboundsCut : ∀ x, H.regularizedStageStart T (s 0) x.val ≤ lo x ∧
        lo x ≤ hi x ∧ hi x ≤ H.regularizedStageEnd T v x.val)
      (Pframe : (i : Fin (2 * N + 2)) → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) →
        ∀ r, TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha i r))
      (_hLag : ∀ i, ContinuousOn (lRegularizedLagrangian (S i) T (alpha i))
        (Icc (a i) (b i)))
      (_hHam : ∀ i, IntervalIntegrable (lHamSq (S i) T (alpha i)) volume (a i) (b i))
      (_hregFrame : ∀ i, ∀ r ∈ Icc (a i) (b i), T - r ^ (2 : ℕ) ∈ (D i).regular)
      (_halphaFrame : ∀ i, ∀ r ∈ Icc (a i) (b i),
        MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha i) r)
      (_hP : ∀ i k r, r ∈ Icc (a i) (b i) →
        DifferentiableAt ℝ (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong.chartRepAt
          (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i) (Pframe i k) r) r)
      (_hDP : ∀ i k, IsLAdapted (S i) T (alpha i) (Pframe i k) (Icc (a i) (b i)))
      (_hONframe : ∀ i k l,
        ((S i).metric (T - (b i) ^ (2 : ℕ))).inner (alpha i (b i))
          (Pframe i k (b i)) (Pframe i l (b i)) = if k = l then 1 else 0)
      (_hindexInt : ∀ i k, IntervalIntegrable
        (lRegularizedIndexIntegrand (S i) T (alpha i)
          (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)))
          volume (a i) (b i))
      (_hscalarJoin : ∀ i : Fin (2 * N + 1),
        (S i.castSucc).scalar (T - (b i.castSucc) ^ (2 : ℕ)) (alpha i.castSucc (b i.castSucc)) =
          (S i.succ).scalar (T - (a i.succ) ^ (2 : ℕ)) (alpha i.succ (a i.succ)))
      (_hlagJoin : ∀ i : Fin (2 * N + 1),
        lRegularizedLagrangian (S i.castSucc) T (alpha i.castSucc) (b i.castSucc) =
          lRegularizedLagrangian (S i.succ) T (alpha i.succ) (a i.succ))
      (_hfield : ∀ i k r, r ∈ Icc (a i) (b i) →
        Filter.EventuallyEq (β := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (nhds r)
          (fun t => (mfderiv 𝓘(ℝ, P) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => f i (z, t)) 0
            (basis k) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
          (fun t => (SMul.smul ((t - s 0) / (v - s 0)) (Pframe i k t : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)))
      (_hvelocityT : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v),
    let action : P × ℝ → ℝ := fun z =>
      H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
      (∑ j : Jstage, lRegularizedAction (SO j) T (fun r => ordinary j (z.1, r)) (lo j) (hi j)) +
      (∑ i : Eevent, lRegularizedAction (SS i) T (fun r => survivor i (z.1, r))
        (hi (jn i)) (lo (jo i))) +
      lRegularizedAction ST T (fun r => tail (z.1, r)) (hi jf) z.2;
    ∃ (Jclock : Set ℝ) (U : Set ((H.stage first).Carrier × ℝ))
      (psi : (H.stage first).Carrier × ℝ → P) (F : (H.stage first).Carrier × ℝ → ℝ),
      (IsOpen Jclock ∧ v ∈ Jclock ∧ Jclock ⊆ KT ∧
      (∀ w ∈ Jclock, 0 < w ∧ hi jf < w ∧ T - w ^ (2 : ℕ) ∈ H.stageDomain first) ∧
      ContDiffOn ℝ 2 action (V ×ˢ KT) ∧
      IsOpen U ∧ (gamma jf v, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) 2 psi U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      psi (gamma jf v, v) = 0 ∧
      F (gamma jf v, v) = ∑ j : Jstage, H.stageRegularizedAction j.val T (gamma j)
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val) ∧
      H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) (gamma jf v) =
        (F (gamma jf v, v) : WithTop ℝ) ∧
      ∀ x ∈ U, psi x ∈ V ∧ x.2 ∈ Jclock ∧
        tail (psi x, x.2) = x.1 ∧ F x = action (psi x, x.2) ∧
        H.regularizedCost first last hle T Bfloor 0 x.2 (gamma jl 0) x.1 ≤
          (F x : WithTop ℝ)) ∧
      (∀ z w, action (z, w) =
        H.stageRegularizedAction last T (gamma jl) 0 (lo jl) +
          finiteJointAction S T f a b (z, w)) ∧
    let q := gamma jf v
    let Loriginal := ∑ x : Jstage, H.stageRegularizedAction x.val T (gamma x)
      (H.regularizedStageStart T 0 x.val) (H.regularizedStageEnd T v x.val)
    let gOriginal := H.stageMetric first (T - v ^ (2 : ℕ))
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v
    let Roriginal := metricScalarAt gOriginal q
    gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
    HasDerivAt (fun w => F (q, w))
      (2 * v ^ (2 : ℕ) * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
    let Woriginal := ∑ x : Jstage,
      ∫ r in H.regularizedStageStart T aCut x.val..H.regularizedStageEnd T v x.val,
        ((1 : ℝ) - aCut ^ (2 : ℕ) / r ^ (2 : ℕ)) * H.stageRegularizedLagrangian x.val T (gamma x) r
    laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q =
      3 / (v - aCut) - v * Roriginal -
        Woriginal / (2 * (v - aCut) ^ (2 : ℕ)) + gOriginal.inner q Vorig Vorig / (4 * v) ∧
    laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
      3 / v - v * Roriginal - Loriginal / (2 * v ^ (2 : ℕ)) +
        gOriginal.inner q Vorig Vorig / (4 * v) + epsilon ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < T ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (T - z.2)) ∈ U}
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (T - z.2) * F (z.1, Real.sqrt (T - z.2))
    IsOpen Omega ∧ (q, T - v ^ (2 : ℕ)) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, T - v ^ (2 : ℕ)) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first last hle T Bfloor 0 (Real.sqrt (T - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (T - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first last hle T Bfloor 0
        (Real.sqrt (T - (T - v ^ (2 : ℕ)))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ (2 : ℕ) * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (T - v ^ (2 : ℕ)) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - eta < deriv (fun t => Aphys (q, t)) (T - v ^ (2 : ℕ)) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q := by
  classical
  intro Jstage Eevent jo jn jf jl gamma hInt hattain rho eta hrho heta epsilon
  have hepsilon : 0 < epsilon := div_pos heta (mul_pos zero_lt_two hv)
  have hStageGap (k : Fin (H.eventCount + 1)) (hk : k ≤ last) :
      H.time k < H.stageEndTime k := by
    have hkT : H.time k < T := (H.time_strictMono.monotone hk).trans_lt hupper.1
    cases k using Fin.lastCases with
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last last) hk
      exact hkT.trans_le (hlast ▸ hupper.2)
    | cast i =>
      simpa only [H.stageEndTime_castSucc] using H.time_strictMono i.castSucc_lt_succ
  have hpos (x : Jstage) :
      H.regularizedStageStart T 0 x.val < H.regularizedStageEnd T v x.val := by
    have hxT : H.time x.val < T :=
      (H.time_strictMono.monotone x.property.2).trans_lt hupper.1
    have hpastEnd : T - v ^ 2 < H.stageEndTime x.val :=
      hpast.2.trans_le (H.stageEndTime_mono x.property.1)
    have hgap : max (T - v ^ 2) (H.time x.val) < min T (H.stageEndTime x.val) :=
      max_lt (lt_min (sub_lt_self T (sq_pos_of_pos hv)) hpastEnd)
        (lt_min hxT (hStageGap x.val x.property.2))
    have hsqrt := Real.sqrt_lt_sqrt
      (sub_nonneg.mpr (min_le_left T (H.stageEndTime x.val))) (sub_lt_sub_left hgap T)
    simpa only [regularizedStageStart, regularizedStageEnd, zero_pow two_ne_zero,
      sub_zero] using hsqrt
  have hreserve : 0 < min rho (Real.sqrt (T - H.time last)) :=
    lt_min hrho (Real.sqrt_pos.mpr (sub_pos.mpr hupper.1))
  obtain ⟨aCut, haCut, haReserve, haV, henergy⟩ :=
    H.exists_small_prefix_trace_energy_lt first last last hle le_rfl T hv gamma hpos
      (fun x hx => (not_lt_of_ge x.property.2 hx).elim) hInt hreserve hepsilon
  have haRho : aCut < rho := haReserve.trans_le (min_le_left _ _)
  have haSqrt : aCut < Real.sqrt (T - H.time last) :=
    haReserve.trans_le (min_le_right _ _)
  have hupperCut : T - aCut ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    constructor
    · have hsq : aCut ^ 2 < T - H.time last := by
        calc
          aCut ^ 2 < (Real.sqrt (T - H.time last)) ^ 2 :=
            (sq_lt_sq₀ haCut.le (Real.sqrt_nonneg _)).2 haSqrt
          _ = T - H.time last := Real.sq_sqrt (sub_nonneg.mpr hupper.1.le)
      exact le_sub_comm.mpr hsq.le
    · exact (sub_le_self T (sq_nonneg aCut)).trans hupper.2
  refine ⟨aCut, haCut, haRho, haV, hupperCut, ?_⟩
  intro lo hi hbounds hiv hprefixAC
    W FC DO DS DT SO SS ST hold hnew N j e s hs hsCut hslo hshi hsnew hsold
    hstail hsv alphaO alphaS alphaT Tag M0 D0 S0 alpha0 Q M D S alpha a b
    f hf hgeoO hgeoS hgeoT hcenter Phi hmetric hjoin hvelocity hfirst g ordinary survivor tail
    hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
    V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
    hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail
    Bframe hexp basis hON hloCut hboundsCut Pframe hLag hHam
    hregFrame halphaFrame hP hDP hONframe hindexInt hscalarJoin hlagJoin hfield hvelocityT action
  have hsPos : 0 < s 0 := by simpa only [hsCut] using haCut
  have hsUpper : T - (s 0) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [hsCut] using hupperCut
  obtain ⟨Jclock, U, psi, F, hsupport, hAction, hjets⟩ :=
    H.exists_smooth_collar_cost_support_with_trace_energy first last hle hv hupper hpast
      Bfloor hscalar gamma lo hi hbounds hiv hprefixAC hInt hattain
      W FC DO DS DT SO SS ST hold hnew j e s hs hslo hshi hsnew hsold hstail hsv
      alphaO alphaS alphaT f hf hgeoO hgeoS hgeoT hcenter Phi hmetric hjoin hvelocity hfirst
      hSO hSS hST hmetricO hmetricT hcross hmetricOld hmetricNew
      V hV h0 KO KS KT hKO hKS hKT hregO hregS hregT
      hfix hjoinOld hjoinNew hjoinTail hcenterO hcenterOld hcenterNew hcenterTail
      Bframe hexp basis hON hsPos hsUpper hloCut hboundsCut Pframe hLag hHam
      hregFrame halphaFrame hP hDP hONframe hindexInt hscalarJoin hlagJoin hfield hvelocityT
  have hgradient := hjets.2.1
  have hclock := hjets.2.2.1
  have htrace := hjets.2.2.2.2.2.2
  refine ⟨Jclock, U, psi, F, hsupport, hAction, ?_⟩
  intro q Loriginal gOriginal Vorig Roriginal
  have hjoint0 :=
    H.interleaved_flow_joint_families (P := P) first last j e (fun k => W (e k))
      (fun k => DO (j k)) (fun k => DS (e k)) DT (fun k => SO (j k))
      (fun k => SS (e k)) ST (fun k => hSO (j k)) (fun k => hSS (e k)) hST
      (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s
  have hmap := hjoint0.2.2.2.2
  have hCenters := (hmap f).2.2.1
  have hTailGerm : (fun r => tail (0, r)) =ᶠ[nhds v] alphaT :=
    (hCenters hcenter).2.2 v (by
      change v ∈ Icc (s (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 3)))
        (s (Fin.last (2 * N + 2)))
      have hlo : s (⟨2 * N + 1, by omega⟩ : Fin (2 * N + 3)) = hi jf := hstail
      rw [hlo, hsv]
      exact ⟨hiv.le, le_rfl⟩)
  have hTailVelocity : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v =
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v := by
    have h1 : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v := by
      unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [hTailGerm.mfderiv_eq]
      rfl
    exact h1.trans hvelocityT
  have hgradientOriginal : gradientFun gOriginal (fun y => F (y, v)) q = Vorig := by
    have h : gradientFun (ST.metric (T - v ^ 2)) (fun y => F (y, v)) q =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v := hgradient
    rw [hmetricT, hTailVelocity] at h
    exact h
  have hclockOriginal : HasDerivAt (fun w => F (q, w))
      (2 * v ^ 2 * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v := by
    have h : HasDerivAt (fun w => F (q, w))
        (2 * v ^ 2 * ST.scalar (T - v ^ 2) q - (1 / 2 : ℝ) *
          (ST.metric (T - v ^ 2)).inner q
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun r => tail (0, r)) v)) v := hclock
    rw [hTailVelocity] at h
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hmetricT] using h
  refine ⟨hgradientOriginal, hclockOriginal, ?_⟩
  intro Woriginal
  have htraceOriginal : laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q =
      3 / (v - aCut) - v * Roriginal - Woriginal / (2 * (v - aCut) ^ 2) +
        gOriginal.inner q Vorig Vorig / (4 * v) := by
    simpa only [hsCut] using htrace
  have htraceApprox : laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
      3 / v - v * Roriginal - Loriginal / (2 * v ^ 2) +
        gOriginal.inner q Vorig Vorig / (4 * v) + epsilon := by
    rw [htraceOriginal]
    exact henergy
  refine ⟨htraceOriginal, htraceApprox, ?_⟩
  intro Omega Aphys
  obtain ⟨hU, hqU, _hpsiSmooth, hFSmooth, _hpsiCenter, hFvalue, hcostF, hsupportNear⟩ :=
    hsupport.2.2.2.2.2
  have hcost : H.regularizedCost first last hle T Bfloor 0 v (gamma jl 0) q =
      (Loriginal : WithTop ℝ) :=
    hcostF.trans (congrArg (fun r : ℝ => (r : WithTop ℝ)) hFvalue)
  have hphysical := H.physical_clock_support_of_same_history_jets first last hle T Bfloor
    hv hpast gamma U F hU hqU hFSmooth hFvalue hcost
    (fun z hz => (hsupportNear z hz).2.2.2.2)
    hgradientOriginal hclockOriginal epsilon htraceApprox
  have hepsilonCancel : 2 * v * epsilon = eta := by
    dsimp only [epsilon]
    rw [div_eq_mul_inv, mul_left_comm,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hv.ne'), mul_one]
  rw [hepsilonCancel] at hphysical
  exact hphysical

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
