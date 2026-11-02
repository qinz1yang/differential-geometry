import Mathlib.LinearAlgebra.StdBasis
import DifferentialGeometry.Analysis.Integration.Integral.DominatedConvergence
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.PolynomialField
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TimePolynomialField
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.TwoPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.TimeParameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.SmoothExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.TraceIntegral
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.FiniteAdaptedJointVariationPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LaplacianBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothCollarGeometryPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothPhysicalCollarSupportPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import DifferentialGeometry.Geometry.TensorField.Coordinates.Derivative
import DifferentialGeometry.Topology.Covering.SmoothLift
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.CurveExtension
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Geometry.Metric.Defs

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_physical_cost_upper_support_of_attained_action
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B 0 v gamma =
      H.regularizedCost first last hle T B 0 v
        (gamma ⟨last, hle, le_rfl⟩ 0) (gamma ⟨first, le_rfl, hle⟩ v))
    (hC1Atv : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel 1
      (gamma ⟨first, le_rfl, hle⟩) v)
    (hcross : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      (H.event i).RegularCrossing
        (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)))
        (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ))))
    {etaError : ℝ} (hetaError : 0 < etaError) :
    let jf : H.StageInterval first last := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first last := ⟨last, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first last,
      H.stageRegularizedAction x.val T (gamma x)
        (H.regularizedStageStart T 0 x.val) (H.regularizedStageEnd T v x.val);
    let gOriginal := H.stageMetric first (T - v ^ (2 : ℕ));
    let Vorig : TangentSpace ThreeModel q := lVelocity (I := ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first last hle T B 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first last hle T B 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ (2 : ℕ) * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (LeviCivita gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ (2 : ℕ)) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < T ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (T - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (T - z.2) * F (z.1, Real.sqrt (T - z.2));
    IsOpen Omega ∧ (q, T - v ^ (2 : ℕ)) ∈ Omega ∧
      ContMDiffOn (ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, T - v ^ (2 : ℕ)) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first last hle T B 0 (Real.sqrt (T - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (T - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first last hle T B 0
        (Real.sqrt (T - (T - v ^ (2 : ℕ)))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ (2 : ℕ) * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (T - v ^ (2 : ℕ)) ∧
      laplacian (LeviCivita gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q =
        2 * v * laplacian (LeviCivita gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (T - v ^ (2 : ℕ)) -
        laplacian (LeviCivita gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q := by
  classical
  intro jf jl q Loriginal gOriginal Vorig Roriginal
  let J := H.StageInterval first last
  let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last}
  let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
    i.val.castSucc_le_succ.trans i.property.2⟩
  let jn (i : E) : J := ⟨i.val.succ,
    i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩
  let N := last.val - first.val
  let P := Fin (Module.finrank ℝ ThreeSpace) → ℝ
  let basis : Module.Basis (Fin (Module.finrank ℝ ThreeSpace)) ℝ P :=
    Pi.basisFun ℝ (Fin (Module.finrank ℝ ThreeSpace))
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hGeometryPacket :=
    H.exists_smooth_physical_collar_geometry_of_attained_action first last hle hv hupper hpast
      hscalar gamma hgammaAC hgammaInt hgammaNodes hmin hC1Atv hcross
  obtain ⟨DT, ST, b, lowT, highT, alphaT, hTailFacts⟩ := hGeometryPacket
  have hST := hTailFacts.1
  have hmetricT := hTailFacts.2.1
  have hbv := hTailFacts.2.2.2.1
  have hlowT := hTailFacts.2.2.2.2.2.1
  have hhighT := hTailFacts.2.2.2.2.2.2.1
  have hregT := hTailFacts.2.2.2.2.2.2.2.1
  have hgeoT := hTailFacts.2.2.2.2.2.2.2.2.2.1
  have hcenterT := hTailFacts.2.2.2.2.2.2.2.2.2.2.1
  have hvalueT := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvelocityT := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCollarPacket := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hTailFacts
  obtain ⟨C, D, hCs, hsD, W, FC, SS, hold, hnew, _c0, _d0, _lift,
      hraw, hReservePacket⟩ := hCollarPacket
  obtain ⟨j, e, c, d, a0, hReserveFacts⟩ := hReservePacket
  have hj0 := hReserveFacts.1
  have ha0 := hReserveFacts.2.2.2.1
  have hcollar := hReserveFacts.2.2.2.2.2.1
  have hSurvivorPacket := hReserveFacts.2.2.2.2.2.2.2.2.2
  obtain ⟨lowS, highS, alphaS, hsurvivorData, hpieces⟩ := hSurvivorPacket
  clear hReserveFacts
  have hSS := fun i : E => (hraw i).2.2.2.2.2.1
  have hCross := fun i : E => (hraw i).2.2.2.2.2.2.1
  have hmetricOld := fun i : E => (hraw i).2.2.2.2.2.2.2.1
  have hmetricNew := fun i : E => (hraw i).2.2.2.2.2.2.2.2.1
  have hrawPhysical := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hraw
  have hmarginS := hsurvivorData.1
  have hregS := hsurvivorData.2.1
  have hgeoS := hsurvivorData.2.2.2.2.1
  have hcenterNew := hsurvivorData.2.2.2.2.2.1
  have hcenterOld := hsurvivorData.2.2.2.2.2.2.1
  clear hsurvivorData
  have hCostPacket :=
    H.exists_smooth_physical_collar_cost_support (P := P) first last hle hv hupper hpast
      B hscalar gamma hgammaInt hmin (rho := a0) (eta := etaError) ha0 hetaError
  obtain ⟨aCut, hCostFacts⟩ := hCostPacket
  have haCut := hCostFacts.1
  have haReserve := hCostFacts.2.1
  have hReceive := hCostFacts.2.2.2.2
  clear hCostFacts
  have hPiecePacket := hpieces aCut ⟨haCut, haReserve⟩
  obtain ⟨lo, hi, s, hPartitionFacts⟩ := hPiecePacket
  have hs := hPartitionFacts.1
  have hs0 := hPartitionFacts.2.1
  have hsv := hPartitionFacts.2.2.1
  have hsb := hPartitionFacts.2.2.2.1
  have hsO := hPartitionFacts.2.2.2.2.1
  have hsS := hPartitionFacts.2.2.2.2.2.1
  have hlo := hPartitionFacts.2.2.2.2.2.2.1
  have hhi := hPartitionFacts.2.2.2.2.2.2.2.1
  have hjoin := hPartitionFacts.2.2.2.2.2.2.2.2.1
  have hgap := hPartitionFacts.2.2.2.2.2.2.2.2.2.1
  have hboundsCut := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.1
  have hprefixAC := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOrdinaryPacket := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hPartitionFacts
  obtain ⟨DO, SO, alphaO, lowO, highO, hordinaryData, hgeometry⟩ := hOrdinaryPacket
  have hSO := hordinaryData.1
  have hmetricO := hordinaryData.2.1
  have hcenterO := hordinaryData.2.2.2.2.1
  have hgeoO := hordinaryData.2.2.2.2.2.1
  have hmarginO := hordinaryData.2.2.2.2.2.2.1
  have hregO := hordinaryData.2.2.2.2.2.2.2.1
  clear hordinaryData
  let DS : E → RealTimeInterval := fun i =>
    RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le
  let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1)
  let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k))
  let D0 : Tag → RealTimeInterval := Sum.elim (fun k => DO (j k))
    (Sum.elim (fun k => DS (e k)) (fun _ => DT))
  let S0 : (k : Tag) → SolutionOn (I := ThreeModel) (M := M0 k) (D0 k) :=
    Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST))
  let alpha0 : (k : Tag) → ℝ → M0 k :=
    Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT))
  let Q := interleavedPieceEquiv N
  let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i)
  let Dpiece : Fin (2 * N + 2) → RealTimeInterval := fun i => D0 (Q.symm i)
  let S : (i : Fin (2 * N + 2)) → SolutionOn (I := ThreeModel) (M := M i) (Dpiece i) :=
    fun i => S0 (Q.symm i)
  let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i)
  let lowFlat : Fin (2 * N + 2) → ℝ := fun i =>
    Sum.elim (fun k => lowO (j k))
      (Sum.elim (fun k => lowS (e k)) (fun _ => lowT)) (Q.symm i)
  let highFlat : Fin (2 * N + 2) → ℝ := fun i =>
    Sum.elim (fun k => highO (j k))
      (Sum.elim (fun k => highS (e k)) (fun _ => highT)) (Q.symm i)
  obtain ⟨hS, hsmFlat, hmarginFlat, hregFlat, hgeoFlat, Phi, hPhi, hcompat⟩ := hgeometry
  have hsPos : 0 < s 0 := by simpa only [hs0] using haCut
  have hVariationPacket :=
    exists_compatible_joint_variation_of_smooth_geodesic_pieces
      (n := 2 * N + 1) S hS T alpha hsmFlat s hs hsPos lowFlat highFlat
      (fun i => (hmarginFlat i).1) (fun i => (hmarginFlat i).2) hregFlat hgeoFlat Phi
      (fun i => (hPhi i).1) (fun i => (hPhi i).2.1)
      (fun i => (hPhi i).2.2.2.1) (fun i => (hPhi i).2.2.2.2.1)
  obtain ⟨_terminalBasis, Pframe, OmegaFrame, Bframe, f, hFramePacket⟩ := hVariationPacket
  have hOmegaFrame := hFramePacket.2.2.1
  have hAdapted := hFramePacket.2.2.2.2.1
  have hONframe := hFramePacket.2.2.2.2.2.2.2.1
  have hLag := hFramePacket.2.2.2.2.2.2.2.2.1
  have hHam := hFramePacket.2.2.2.2.2.2.2.2.2.1
  have hregFrame := hFramePacket.2.2.2.2.2.2.2.2.2.2.1
  have hP := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.1
  have hindexInt := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscalarJoin := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlagJoin := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJointPacket := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hFramePacket
  have hf := hJointPacket.1
  have hcenter := hJointPacket.2.1
  have hfield := hJointPacket.2.2.1
  have hfirst := hJointPacket.2.2.2.1
  have hjoins := hJointPacket.2.2.2.2.1
  have hexp := hJointPacket.2.2.2.2.2.1
  have hON := hJointPacket.2.2.2.2.2.2
  clear hJointPacket
  let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f
  let ordinary : (x : J) → P × ℝ → (H.stage x.val).Carrier :=
    (Equiv.piCongrLeft' (fun x : J => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
      (fun k => g (.inl k))
  let survivor : (i : E) → P × ℝ → W i :=
    (Equiv.piCongrLeft' (fun i : E => P × ℝ → W i) e.symm).symm
      (fun k => g (.inr (.inl k)))
  let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0))
  have hOeq (k) : ordinary (j k) = g (.inl k) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hSeq (k) : survivor (e k) = g (.inr (.inl k)) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hgeq (i : Fin (2 * N + 2)) : g (Q.symm i) = f i :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hOL (k : Fin (N + 1)) : s (Q (.inl k)).castSucc = lo (j k) := (hsO k).1
  have hOR (k : Fin (N + 1)) : s (Q (.inl k)).succ = hi (j k) := (hsO k).2
  have hSL (k : Fin N) : s (Q (.inr (.inl k))).castSucc = hi (jn (e k)) :=
    (hsS k).1.trans (hjoin (e k)).1.symm
  have hSR (k : Fin N) : s (Q (.inr (.inl k))).succ = lo (jo (e k)) :=
    (hsS k).2.trans (hjoin (e k)).2.symm
  have hTL : s (Fin.last (2 * N + 1)).castSucc = hi jf := hsb.trans hhi.symm
  have hTLlit : s ⟨2 * N + 1, by omega⟩ = hi jf := hTL
  have hqTail : Q (.inr (.inr 0)) = Fin.last (2 * N + 1) :=
    (interleavedPieceEquiv_values N).2.2
  have hqZero : Q (.inl 0) = 0 := rfl
  have htailIndex : Q.symm (Fin.last (2 * N + 1)) = .inr (.inr 0) := by
    rw [← hqTail, Q.symm_apply_apply]
  have hbounds (x : J) : H.regularizedStageStart T 0 x.val ≤ lo x ∧ lo x ≤ hi x ∧
      hi x ≤ H.regularizedStageEnd T v x.val :=
    ⟨(hgap x).1.le, (hgap x).2.1.le, (hgap x).2.2.le⟩
  have hgeoS' (i : E) : IsLRegularizedGeodesicOn (SS i) T (alphaS i)
      (Icc (hi (jn i)) (lo (jo i))) := by
    have e1 : hi (jn i) = c i := (hjoin i).1
    have e2 : lo (jo i) = d i := (hjoin i).2
    rw [e1, e2]
    exact hgeoS i
  have hgeoT' : IsLRegularizedGeodesicOn ST T alphaT (Icc (hi jf) v) := by
    have e : hi jf = b := hhi
    rw [e]
    exact hgeoT
  have hstrict (i : E) : hi (jn i) < Real.sqrt (T - H.time i.val.succ) ∧
      Real.sqrt (T - H.time i.val.succ) < lo (jo i) := by
    rw [(hjoin i).1, (hjoin i).2]
    exact ⟨(hcollar i).2.1, (hcollar i).2.2.1⟩
  have hphysical (i : E) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      T - r ^ 2 ∈ Ioo (C i) (D i) := by
    rw [(hjoin i).1, (hjoin i).2] at hr
    exact hrawPhysical i r (Ioo_subset_Icc_self ((hcollar i).2.2.2.2 hr))
  have hc (i : E) : 0 ≤ hi (jn i) :=
    (Real.sqrt_nonneg _).trans ((hbounds (jn i)).1.trans (hbounds (jn i)).2.1)
  have hwclock (i : E) : T - (Real.sqrt (T - H.time i.val.succ)) ^ 2 = H.time i.val.succ := by
    rw [Real.sq_sqrt (sub_nonneg.mpr ((H.time_strictMono.monotone i.property.2).trans hupper.1.le))]
    ring
  have hOldHalf (i : E) (r : ℝ)
      (hr : r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i))) :
      (SS i).base.metric (T - r ^ 2) =
        localPullMetric (H.stageMetric i.val.castSucc (T - r ^ 2))
          (fun z : W i => z.val.val) (hold i) := by
    have hpr := hphysical i r ⟨((hstrict i).1.trans hr.1).le, hr.2.le⟩
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hr.1.le)).mpr hr.1
    have ht : T - r ^ 2 < H.time i.val.succ := by linarith only [hsq, hwclock i]
    exact hmetricOld i _ ⟨hpr.1.le, ht⟩
  have hNewHalf (i : E) (r : ℝ)
      (hr : r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ))) :
      (SS i).base.metric (T - r ^ 2) =
        localPullMetric (H.stageMetric i.val.succ (T - r ^ 2))
          (fun z : W i => FC i z.val) (hnew i) := by
    have hpr := hphysical i r ⟨hr.1.le, (hr.2.trans (hstrict i).2).le⟩
    have hsq := (sq_lt_sq₀ ((hc i).trans hr.1.le) (Real.sqrt_nonneg _)).mpr hr.2
    have ht : H.time i.val.succ < T - r ^ 2 := by linarith only [hsq, hwclock i]
    exact hmetricNew i _ ⟨ht.le, hpr.2.le⟩
  obtain ⟨_, _, _, _, hmap⟩ :=
    H.interleaved_flow_joint_families (P := P) first last j e (fun k => W (e k))
      (fun k => DO (j k)) (fun k => DS (e k)) DT (fun k => SO (j k))
      (fun k => SS (e k)) ST (fun k => hSO (j k)) (fun k => hSS (e k)) hST
      (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s
  obtain ⟨_, _, hCenters, _⟩ := hmap f
  have hgc := hCenters hcenter
  have hOCenter (x : J) (r : ℝ) (hr : r ∈ Icc (lo x) (hi x)) :
      ordinary x (0, r) = gamma x r := by
    obtain ⟨k, rfl⟩ := j.surjective x
    rw [hOeq]
    exact ((hgc.1 k r (by
      change r ∈ Icc (s (Q (.inl k)).castSucc) (s (Q (.inl k)).succ)
      simpa only [hOL, hOR] using hr)).self_of_nhds).trans (hcenterO _ hr)
  have hSCenter (i : E) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      survivor i (0, r) = alphaS i r := by
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hSeq]
    exact (hgc.2.1 k r (by
      change r ∈ Icc (s (Q (.inr (.inl k))).castSucc) (s (Q (.inr (.inl k))).succ)
      simpa only [hSL, hSR] using hr)).self_of_nhds
  have hTCenter (r : ℝ) (hr : r ∈ Icc (hi jf) v) : tail (0, r) = gamma jf r :=
    (hgc.2.2 r ⟨(le_of_eq hTLlit).trans hr.1, hr.2.trans (le_of_eq hsv.symm)⟩).self_of_nhds.trans
      (hcenterT ⟨(le_of_eq hhi.symm).trans hr.1, hr.2⟩)
  have hFirstClock : lo jl = s 0 := hlo.trans hs0.symm
  have hFirstValue (z : P) : HEq (ordinary jl (z, lo jl)) (f 0 (z, s 0)) := by
    have hidx : Q.symm 0 = .inl 0 := by rw [← hqZero, Q.symm_apply_apply]
    have heq : g (Q.symm 0) (z, s 0) = f 0 (z, s 0) := congrFun (hgeq 0) (z, s 0)
    have hpoint := (congr_arg_heq (fun k => g k (z, s 0)) hidx.symm).trans (heq_of_eq heq)
    have hOzero : HEq (ordinary jl (z, lo jl)) (ordinary (j 0) (z, lo jl)) :=
      congr_arg_heq (fun x => ordinary x (z, lo jl)) hj0.symm
    rw [hOeq, hFirstClock] at hOzero
    simpa only [hFirstClock] using hOzero.trans hpoint
  have hFirstCenter : HEq (gamma jl (lo jl)) (alpha 0 (s 0)) := by
    have hidx : Q.symm 0 = .inl 0 := by rw [← hqZero, Q.symm_apply_apply]
    have hleft : HEq (alpha 0 (s 0)) (alphaO (j 0) (s 0)) := by
      change HEq (alpha0 (Q.symm 0) (s 0)) _
      exact congr_arg_heq (fun k => alpha0 k (s 0)) hidx
    have hv := hcenterO jl (left_mem_Icc.mpr (hgap jl).2.1.le)
    have hEq : HEq (gamma jl (lo jl)) (alphaO (j 0) (s 0)) := by
      have hpoint := congr_arg_heq (fun x => alphaO x (lo jl)) hj0.symm
      rw [hFirstClock] at hpoint
      exact (heq_of_eq hv.symm).trans (by simpa only [hFirstClock] using hpoint)
    exact hEq.trans hleft.symm
  have hfix (z : P) : ordinary jl (z, lo jl) = gamma jl (lo jl) :=
    eq_of_heq ((hFirstValue z).trans ((heq_of_eq (hfirst z)).trans hFirstCenter.symm))
  have hmatches (z : P) :
      (∀ i, ordinary (jn i) (z, hi (jn i)) = FC i (survivor i (z, hi (jn i))).val) ∧
      (∀ i, ordinary (jo i) (z, lo (jo i)) = (survivor i (z, lo (jo i))).val.val) ∧
      ordinary jf (z, hi jf) = tail (z, hi jf) :=
    hcompat P f z (hjoins z)
  have hexp' := hexp
  have hON' := hON
  have hsv' : s (Fin.last (2 * N + 1 + 1)) = v := hsv
  rw [hsv'] at hexp'
  rw [hsv'] at hON'
  rw [← hgeq (Fin.last (2 * N + 1))] at hexp'
  have htailPacket (k : Tag) (hk : k = .inr (.inr 0))
      (hexpK : (fun z => g k (z, v)) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap ((S0 k).base.metric (T - v ^ 2)) (alpha0 k v)
          (show TangentSpace ThreeModel (alpha0 k v) from Bframe z)))
      (hONK : ∀ k1 k2,
        ((S0 k).base.metric (T - v ^ 2)).inner (alpha0 k v)
          (show TangentSpace ThreeModel (alpha0 k v) from Bframe (Pi.single k1 1))
          (show TangentSpace ThreeModel (alpha0 k v) from Bframe (Pi.single k2 1)) =
            if k1 = k2 then 1 else 0) :
      ((fun z => tail (z, v)) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap (ST.base.metric (T - v ^ 2)) (gamma jf v)
          (show TangentSpace ThreeModel (gamma jf v) from Bframe z))) ∧
      (∀ k1 k2, (ST.base.metric (T - v ^ 2)).inner (gamma jf v)
        (show TangentSpace ThreeModel (gamma jf v) from Bframe (Pi.single k1 1))
        (show TangentSpace ThreeModel (gamma jf v) from Bframe (Pi.single k2 1)) =
          if k1 = k2 then 1 else 0) := by
    subst k
    have hvalueT' : alphaT v = gamma jf v := hvalueT
    constructor
    · have h : (fun z => tail (z, v)) =ᶠ[𝓝 (0 : P)]
          (fun z => expMap (ST.base.metric (T - v ^ 2)) (alphaT v)
            (show TangentSpace ThreeModel (alphaT v) from Bframe z)) := hexpK
      rw [hvalueT'] at h
      exact h
    · have h : ∀ k1 k2, (ST.base.metric (T - v ^ 2)).inner (alphaT v)
          (show TangentSpace ThreeModel (alphaT v) from Bframe (Pi.single k1 1))
          (show TangentSpace ThreeModel (alphaT v) from Bframe (Pi.single k2 1)) =
            if k1 = k2 then 1 else 0 := hONK
      rw [hvalueT'] at h
      exact h
  obtain ⟨hexpPhysical, hONPhysical⟩ := htailPacket _ htailIndex hexp' hON'
  have hbasisON : ∀ k1 k2, (ST.base.metric (T - v ^ 2)).inner (gamma jf v)
      (show TangentSpace ThreeModel (gamma jf v) from Bframe (basis k1))
      (show TangentSpace ThreeModel (gamma jf v) from Bframe (basis k2)) =
        if k1 = k2 then 1 else 0 := by
    intro k1 k2
    rw [show basis k1 = Pi.single k1 1 from Pi.basisFun_apply ℝ _ k1,
      show basis k2 = Pi.single k2 1 from Pi.basisFun_apply ℝ _ k2]
    exact hONPhysical k1 k2
  have hfield' : ∀ i k r, r ∈ Icc (s i.castSucc) (s i.succ) →
      Filter.EventuallyEq (β := ThreeSpace) (𝓝 r)
        (fun t => (mfderiv 𝓘(ℝ, P) ThreeModel (fun z => f i (z, t)) 0
          (basis k) : ThreeSpace))
        (fun t =>
          (SMul.smul ((t - s 0) / (v - s 0)) (Pframe i k t : ThreeSpace) : ThreeSpace)) := by
    intro i k r hr
    have h := hfield i k r hr
    rw [hsv'] at h
    rw [show basis k = Pi.single k 1 from Pi.basisFun_apply ℝ _ k]
    exact h
  have hindexInt' : ∀ i k, IntervalIntegrable
      (lRegularizedIndexIntegrand (S i) T (alpha i)
        (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : ThreeSpace) : ThreeSpace))
        (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : ThreeSpace) : ThreeSpace)))
      volume
      (s i.castSucc) (s i.succ) := by
    intro i k
    have h := hindexInt i k
    rw [hsv'] at h
    exact h
  let KO : J → Set ℝ := fun x => Ioo (lowO x) (highO x)
  let KS : E → Set ℝ := fun i => Ioo (lowS i) (highS i)
  let KT : Set ℝ := Ioo lowT highT
  have hKO (x : J) : IsOpen (KO x) ∧ IsPreconnected (KO x) ∧ lo x ∈ KO x ∧ hi x ∈ KO x :=
    ⟨isOpen_Ioo, isPreconnected_Ioo,
      ⟨(hmarginO x).1, (hgap x).2.1.trans (hmarginO x).2⟩,
      ⟨(hmarginO x).1.trans (hgap x).2.1, (hmarginO x).2⟩⟩
  have hKS (i : E) : IsOpen (KS i) ∧ IsPreconnected (KS i) ∧
      hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i := by
    rw [(hjoin i).1, (hjoin i).2]
    have hcd := (hcollar i).2.1.trans (hcollar i).2.2.1
    exact ⟨isOpen_Ioo, isPreconnected_Ioo,
      ⟨(hmarginS i).1, hcd.trans (hmarginS i).2⟩,
      ⟨(hmarginS i).1.trans hcd, (hmarginS i).2⟩⟩
  have hKT : IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT := by
    rw [hhi]
    exact ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨hlowT, hbv.trans hhighT⟩,
      ⟨hlowT.trans hbv, hhighT⟩⟩
  have hReceivedPacket :=
    hReceive lo hi hbounds (by simpa only [hhi] using hbv)
      (by simpa only [hlo] using hprefixAC)
      W FC DO DS DT SO SS ST hold hnew j e s hs hs0 hOL hOR hSL hSR hTL hsv
      alphaO alphaS alphaT f hf hgeoO hgeoS' hgeoT' hcenter Phi
      (fun i => (hPhi i).2.2.2.1) hjoins (fun i => (hPhi i).2.2.2.2.1) hfirst
      hSO hSS hST hmetricO hmetricT hCross hOldHalf hNewHalf
      univ isOpen_univ (mem_univ _) KO KS KT hKO hKS hKT hregO hregS hregT
      (fun z _ => hfix z) (fun z _ => (hmatches z).2.1)
      (fun z _ => (hmatches z).1) (fun z _ => (hmatches z).2.2)
      hOCenter
      (fun i r hr => by
        change (survivor i (0, r)).val.val = gamma (jo i) r
        rw [hSCenter i r ⟨(hstrict i).1.le.trans hr.1, hr.2⟩]
        exact hcenterOld i (by simpa only [(hjoin i).2] using hr))
      (fun i r hr => by
        change FC i (survivor i (0, r)).val = gamma (jn i) r
        rw [hSCenter i r ⟨hr.1, hr.2.trans (hstrict i).2.le⟩]
        exact hcenterNew i (by simpa only [(hjoin i).1] using hr))
      hTCenter Bframe hexpPhysical basis hbasisON hFirstClock
      (by simpa only [hs0] using hboundsCut) Pframe hLag hHam hregFrame
      (fun i _ _ => (hsmFlat i).mdifferentiableAt (by simp)) hP
      (fun i k r hr => hAdapted i k r ((hOmegaFrame i).2.1 hr))
      (fun i k l => hONframe i (s i.succ) (right_mem_Icc.mpr
        (hs.monotone i.castSucc_le_succ)) k l)
      hindexInt' hscalarJoin hlagJoin hfield' hvelocityT
  obtain ⟨Jclock, U, psi, F, hReceivedFacts⟩ := hReceivedPacket
  have hsupport := hReceivedFacts.1
  have hjets := hReceivedFacts.2.2
  clear hReceivedFacts
  have hU := hsupport.2.2.2.2.2.1
  have hqU := hsupport.2.2.2.2.2.2.1
  have hFSmooth := hsupport.2.2.2.2.2.2.2.2.1
  have hFvalue := hsupport.2.2.2.2.2.2.2.2.2.2.1
  have hcostF := hsupport.2.2.2.2.2.2.2.2.2.2.2.1
  have hsupportNear := hsupport.2.2.2.2.2.2.2.2.2.2.2.2
  clear hsupport
  have hgradient := hjets.1
  have hclock := hjets.2.1
  have htraceApprox := hjets.2.2.2.1
  have hphysicalSupport := hjets.2.2.2.2
  clear hjets
  exact ⟨U, F, hU, hqU, hFSmooth, hFvalue, hcostF,
    (fun z hz => (hsupportNear z hz).2.2.2.2), hgradient, hclock, htraceApprox,
    hphysicalSupport⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
