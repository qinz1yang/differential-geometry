import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfNarrowTupleC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.BlockStepDefsC11W

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockStep_of_astraStepShape_C11W {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (j : ℕ)
    (hshape : ∀ X : BlockState_C11W pBase C P g j, X.DistanceData Cdist →
      ∃ ℓ : BlockLookahead_C11W X,
        ℓ.nextClass.HasReserveQuality Dstar εReserve ∧ ℓ.nextClass.HasDistanceExtension Cdist ∧
        0 < ℓ.rNext ∧ ℓ.rNext ≤ X.radius ∧ ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹ ∧
        ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax ∧
        ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
        ∀ accuracyCap : ℝ, 0 < accuracyCap →
          ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ X.parameters.delta (preparedSpatialHorizon j) ∧
            d ≤ accuracyCap ∧
          ∃ Y : BlockState_C11W pBase C P g (j + 1),
            Y.radius = ℓ.rNext ∧ Y.shift = X.history.time (Fin.last X.history.eventCount) ∧
            Y.offset = X.history.eventCount ∧
            Y.nativeStage = X.native.stage (Fin.last X.native.eventCount) ∧
            HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount)) ∧
            HEq Y.prepared ℓ.nextClass ∧ Y.DistanceData Cdist ∧
            PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d ∧
            Nonempty (PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut))
    (hderiv : ∀ (X : BlockState_C11W pBase C P g j) (Y : BlockState_C11W pBase C P g (j + 1))
      (ℓ : BlockLookahead_C11W X) (req : BlockRequest_C11W) (d : ℝ),
      Inv_C11W Cdist cMax Dstar εReserve X → PhysicalExtension_C11W X Y ℓ req d →
      TimeDerivativeControl_C11W Y) :
    BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j := by
  intro X hX
  obtain ⟨ℓ, hres, hdist, hr, hrle, hQ, hfit, make⟩ := hshape X hX.distance
  refine ⟨ℓ, lookaheadReady_of_class_C11W ℓ hr hrle hQ hfit hres hdist, ?_⟩
  intro req hreq
  obtain ⟨d, hd, hd1, -, hdcap, Y, hrad, hshift, hoff, hstage, hmetric, hprep, hYdist, hsucc,
    hret⟩ := make req.epsCut req.Dcut req.mcut hreq.epsCut_pos hreq.Dcut_pos req.accuracyCap
      hreq.cap_pos
  have hPE : PhysicalExtension_C11W X Y ℓ req d :=
    ⟨hsucc, hd, hd1, hdcap, hshift, hoff, hstage, hmetric, hrad, hprep, hret⟩
  obtain ⟨hQall, hRes⟩ := preparedClass_heq_transport_C11W hstage hmetric
    (congrArg (fun s => (3 : ℝ) ^ (j + 1) - s) hshift) hprep Dstar εReserve
  refine ⟨Y, d, hPE, ⟨?_, hRes.mpr hres, hYdist, hderiv X Y ℓ req d hX hPE⟩⟩
  rw [hrad, hQall]
  exact hfit

theorem a12_of_blockSteps_C11W (P : OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ)
    (X₀ : BlockState_C11W pBase C P g 0) (hX₀ : Inv_C11W Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1)
    (hstep : ∀ j, BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower_C11W pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ →
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A T.toChain).delta
          (diagonalAccuracy_C11S (chainDiagonal_C11A T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨T, hT, -⟩ := exists_chain_of_blockSteps_C11W hstep X₀ hX₀ hhist hrad
  exact exists_surgery_with_decaying_accuracy_of_someChain_C11A P g
    ⟨pBase, C, T.toChain, hS8 T hT⟩

theorem a12_of_preparedBase_C11W (P : OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (hcMax : 0 < cMax)
    (prepared : ClosedBirthPreparedClass pBase C P g 1) (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist)
    (hres : prepared.HasReserveQuality Dstar εReserve)
    (hstep : ∀ j, BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower_C11W pBase C P g Cdist cMax Dstar εReserve,
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A T.toChain).delta
          (diagonalAccuracy_C11S (chainDiagonal_C11A T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨X₀, hX₀, hhist, hrad⟩ :=
    exists_inv_base_C11W Cdist cMax Dstar εReserve hcMax prepared hbase hprepared hres
  exact a12_of_blockSteps_C11W P g pBase C Cdist cMax Dstar εReserve X₀ hX₀ hhist hrad hstep
    fun T _ => hS8 T

end DifferentialGeometry.RicciFlow.LongTime
