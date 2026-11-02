import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockStep_of_astraStepShape {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (j : ℕ)
    (hshape : ∀ X : BlockState pBase C P g j, X.DistanceData Cdist →
      ∃ ℓ : BlockLookahead X,
        ℓ.nextClass.HasReserveQuality Dstar εReserve ∧ ℓ.nextClass.HasDistanceExtension Cdist ∧
        0 < ℓ.rNext ∧ ℓ.rNext ≤ X.radius ∧ ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹ ∧
        ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax ∧
        ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
        ∀ accuracyCap : ℝ, 0 < accuracyCap →
          ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ X.parameters.delta (preparedSpatialHorizon j) ∧
            d ≤ accuracyCap ∧
          ∃ Y : BlockState pBase C P g (j + 1),
            Y.radius = ℓ.rNext ∧ Y.shift = X.history.time (Fin.last X.history.eventCount) ∧
            Y.offset = X.history.eventCount ∧
            Y.nativeStage = X.native.stage (Fin.last X.native.eventCount) ∧
            HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount)) ∧
            HEq Y.prepared ℓ.nextClass ∧ Y.DistanceData Cdist ∧
            PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d ∧
            Nonempty (PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut))
    (hderiv : ∀ (X : BlockState pBase C P g j) (Y : BlockState pBase C P g (j + 1))
      (ℓ : BlockLookahead X) (req : BlockRequest) (d : ℝ),
      Inv Cdist cMax Dstar εReserve X → PhysicalExtension X Y ℓ req d →
      TimeDerivativeControl Y) :
    BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  intro X hX
  obtain ⟨ℓ, hres, hdist, hr, hrle, hQ, hfit, make⟩ := hshape X hX.distance
  refine ⟨ℓ, lookaheadReady_of_class ℓ hr hrle hQ hfit hres hdist, ?_⟩
  intro req hreq
  obtain ⟨d, hd, hd1, -, hdcap, Y, hrad, hshift, hoff, hstage, hmetric, hprep, hYdist, hsucc,
    hret⟩ := make req.epsCut req.Dcut req.mcut hreq.epsCut_pos hreq.Dcut_pos req.accuracyCap
      hreq.cap_pos
  have hPE : PhysicalExtension X Y ℓ req d :=
    ⟨hsucc, hd, hd1, hdcap, hshift, hoff, hstage, hmetric, hrad, hprep, hret⟩
  obtain ⟨hQall, hRes⟩ := preparedClass_heq_transport hstage hmetric
    (congrArg (fun s => (3 : ℝ) ^ (j + 1) - s) hshift) hprep Dstar εReserve
  refine ⟨Y, d, hPE, ⟨?_, hRes.mpr hres, hYdist, hderiv X Y ℓ req d hX hPE⟩⟩
  rw [hrad, hQall]
  exact hfit

theorem a12_of_blockSteps (P : OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ →
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
          (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨T, hT, -⟩ := exists_chain_of_blockSteps hstep X₀ hX₀ hhist hrad
  exact exists_surgery_with_decaying_accuracy_of_someChain P g
    ⟨pBase, C, T.toChain, hS8 T hT⟩

theorem a12_of_preparedBase (P : OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (hcMax : 0 < cMax)
    (prepared : ClosedBirthPreparedClass pBase C P g 1) (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist)
    (hres : prepared.HasReserveQuality Dstar εReserve)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
          (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨X₀, hX₀, hhist, hrad⟩ :=
    exists_inv_base Cdist cMax Dstar εReserve hcMax prepared hbase hprepared hres
  exact a12_of_blockSteps P g pBase C Cdist cMax Dstar εReserve X₀ hX₀ hhist hrad hstep
    fun T _ => hS8 T

end DifferentialGeometry.RicciFlow.LongTime
