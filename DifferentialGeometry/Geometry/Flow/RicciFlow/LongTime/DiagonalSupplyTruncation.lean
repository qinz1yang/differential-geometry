module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.UniformCapWindowScalarLowerBoundTruncated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataDiagonal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateKdataDiagonal

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_exists_capPoint_of_diagonal_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ≥0, ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters},
      AntitoneOn q.neckRadius (Ici 0) →
      DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q → Tendsto q.delta atTop (𝓝 0) →
      DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q →
      ∀ (ind : ℕ → ℕ) (Q tK : ℕ → ℝ),
      (∀ n (j' : Fin (F.tower.history (ind n)).eventCount),
        ((F.tower.history (ind n)).toHistory.event j').incoming.DerivativeBoundBefore C (Q n)
          (min ((F.tower.history (ind n)).time j'.succ) (tK n))) →
      ∃ Tmin : ℕ → ℝ, ∀ T₀ : ℕ → ℝ, (∀ n, Tmin n ≤ T₀ n) →
      ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
      ∀ {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ},
      (∀ n, (F.tower.history (ind n)).time (j n).castSucc < t n) →
      (∀ n, t n < (F.tower.history (ind n)).time (j n).succ) →
      (∀ n, t n ≤ tK n) →
      ∀ {yG : ∀ n, ((F.tower.history (ind n)).stage (j n).castSucc).Carrier} {R : ℕ → ℝ},
      (∀ n, R n = ((F.tower.history (ind n)).toHistory.event (j n)).incoming.flow.scalar (t n)
        (yG n)) →
      (∀ n (i : Fin (F.tower.history (ind n)).eventCount)
        (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ)
        (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        t n - (F.tower.history (ind n)).time i.succ ≤
          (((recordsK n i hi).static b).neck.scale)⁻¹ →
        R n < c * ((recordsK n i hi).static b).neck.scale) →
      ∀ n, ¬ ∃ (i : Fin (F.tower.history (ind n)).eventCount)
          (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ)
          (hl : i.succ ≤ (j n).castSucc)
          (A : Surgery.Topology.BackwardPointTrace (F.tower.history (ind n)).toHistory i.succ (j n).castSucc hl
            (yG n))
          (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex)
          (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
          A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
            ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
            t n - (F.tower.history (ind n)).time i.succ ≤
              (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨c, hc, hall⟩ := hnotK_of_diagonal_cws_T.{u}
  refine ⟨c, hc, fun C {P g F q} hanti hP5L hδq records ind Q tK hslab => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, hCb, hζ, hδ, hRn, hm₀, hdiag⟩ := hall C
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  obtain ⟨Tmin, hT⟩ := diagonalPack_of_lateKdata (H := F.tower.history) (q := q) Cb Rn ζ δ₀
    m₀ hCb (fun n => (hζ n).1) (fun n => (hδ n).1) ha₀ Q hP5L hδq hanti
  refine ⟨Tmin, fun T₀ hT₀ => ?_⟩
  obtain ⟨p, recordsK, hcan, hδF, hacc, hrad, hord, hbirth, hbirthA⟩ := hT T₀ hT₀ ind
  refine ⟨p, recordsK, fun {j t} hjt htj htK {yG R} hRn' hsep => ?_⟩
  exact hdiag (K := fun n => F.tower.history (ind n)) hjt htj (pF := fun _ => q)
    (fun n i => records (ind n) i) (a₀ := a₀) (fun n x => hHI (ind n) x) hcan hδF hacc hrad hord
    htK hslab hbirth hbirthA hRn' hsep

theorem not_exists_capPoint_of_diagonal_supply_nominal :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ≥0, ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
      {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters},
      AntitoneOn q.neckRadius (Ici 0) →
      Tendsto q.delta atTop (𝓝 0) →
      ∀ (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q),
      (∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : Surgery.Topology.CutoffParameters,
        p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
        p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
        m ≤ p.modelOrder ∧ ∃ rs : ∀ i : Fin (F.tower.history k).eventCount,
          T ≤ (F.tower.history k).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i p,
        (∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((rs i hi).static b)) ∧
        ∀ i hi, (rs i hi).nominalRadius = (records k i).nominalRadius ∧
          (rs i hi).delta = (records k i).delta ∧
          (rs i hi).order = (records k i).order ∧
          (∀ α, HEq ((rs i hi).neck α) ((records k i).neck α)) ∧
          (∀ b, ((rs i hi).static b).neck.scale = ((records k i).static b).neck.scale) ∧
          ∀ (b) (z : Topology.Manifold.ThreeBall),
            ((rs i hi).static b).inclusion (((rs i hi).static b).witness.cap z) =
              ((records k i).static b).inclusion (((records k i).static b).witness.cap z)) →
      ∀ (ind : ℕ → ℕ) (Q tK : ℕ → ℝ),
      (∀ n (j' : Fin (F.tower.history (ind n)).eventCount),
        ((F.tower.history (ind n)).toHistory.event j').incoming.DerivativeBoundBefore C (Q n)
          (min ((F.tower.history (ind n)).time j'.succ) (tK n))) →
      ∃ Tmin : ℕ → ℝ, ∀ T₀ : ℕ → ℝ, (∀ n, Tmin n ≤ T₀ n) →
      ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
      ((∀ n, (p n).delta = q.delta) ∧ (∀ n, (p n).recenterConstant = q.recenterConstant) ∧
        ∀ n (i : Fin (F.tower.history (ind n)).eventCount)
          (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ),
          (recordsK n i hi).nominalRadius = (records (ind n) i).nominalRadius ∧
          (recordsK n i hi).delta = (records (ind n) i).delta ∧
          (recordsK n i hi).order = (records (ind n) i).order ∧
          (∀ α, HEq ((recordsK n i hi).neck α) ((records (ind n) i).neck α)) ∧
          (∀ b, ((recordsK n i hi).static b).neck.scale =
            ((records (ind n) i).static b).neck.scale) ∧
          ∀ (b) (z : Topology.Manifold.ThreeBall),
            ((recordsK n i hi).static b).inclusion
                (((recordsK n i hi).static b).witness.cap z) =
              ((records (ind n) i).static b).inclusion
                (((records (ind n) i).static b).witness.cap z)) ∧
      ∀ {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ},
      (∀ n, (F.tower.history (ind n)).time (j n).castSucc < t n) →
      (∀ n, t n < (F.tower.history (ind n)).time (j n).succ) →
      (∀ n, t n ≤ tK n) →
      ∀ {yG : ∀ n, ((F.tower.history (ind n)).stage (j n).castSucc).Carrier} {R : ℕ → ℝ},
      (∀ n, R n = ((F.tower.history (ind n)).toHistory.event (j n)).incoming.flow.scalar (t n)
        (yG n)) →
      (∀ n (i : Fin (F.tower.history (ind n)).eventCount)
        (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ)
        (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        t n - (F.tower.history (ind n)).time i.succ ≤
          (((recordsK n i hi).static b).neck.scale)⁻¹ →
        R n < c * ((recordsK n i hi).static b).neck.scale) →
      ∀ n, ¬ ∃ (i : Fin (F.tower.history (ind n)).eventCount)
          (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ)
          (hl : i.succ ≤ (j n).castSucc)
          (A : Surgery.Topology.BackwardPointTrace (F.tower.history (ind n)).toHistory i.succ (j n).castSucc hl
            (yG n))
          (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex)
          (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
          A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
            ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
            t n - (F.tower.history (ind n)).time i.succ ≤
              (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨c, hc, hall⟩ := hnotK_of_diagonal_cws_T.{u}
  refine ⟨c, hc, fun C {P g F q} hanti hδq records hP5L ind Q tK hslab => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, hCb, hζ, hδ, hRn, hm₀, hdiag⟩ := hall C
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  obtain ⟨Tmin, hT⟩ := diagonalPack_nom (H := F.tower.history) (q := q) records Cb Rn ζ δ₀
    m₀ hCb (fun n => (hζ n).1) (fun n => (hδ n).1) ha₀ Q hP5L hδq hanti
  refine ⟨Tmin, fun T₀ hT₀ => ?_⟩
  obtain ⟨p, recordsK, hcan, hδF, hacc, hrad, hord, hbirth, hbirthA, hpδ, hprc, hnom⟩ :=
    hT T₀ hT₀ ind
  refine ⟨p, recordsK, ⟨hpδ, hprc, hnom⟩, fun {j t} hjt htj htK {yG R} hRn' hsep => ?_⟩
  exact hdiag (K := fun n => F.tower.history (ind n)) hjt htj (pF := fun _ => q)
    (fun n i => records (ind n) i) (a₀ := a₀) (fun n x => hHI (ind n) x) hcan hδF hacc hrad hord
    htK hslab hbirth hbirthA hRn' hsep

end DifferentialGeometry.RicciFlow.LongTime
