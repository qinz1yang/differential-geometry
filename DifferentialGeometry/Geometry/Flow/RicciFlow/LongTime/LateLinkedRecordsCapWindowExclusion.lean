import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SequentialCapWindowWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataDiagonal
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_exists_capWindowPoint_of_lateKData {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (Ctime₀ : ℝ≥0) (Cs : ℝ), 0 < Ctime₀ ∧ 1 ≤ Cs ∧
    ∀ (C : ℝ≥0) {θ : ℕ → ℝ}, (∀ n, θ n < 1) →
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {q : CutoffParameters},
      AntitoneOn q.neckRadius (Ici 0) →
      DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q → Tendsto q.delta atTop (𝓝 0) →
      DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q →
      ∀ (ind : ℕ → ℕ) (Q : ℕ → ℝ), (∀ n, 0 < Q n) →
      ∃ Tmin : ℕ → ℝ, ∀ T₀ : ℕ → ℝ, (∀ n, Tmin n ≤ T₀ n) →
      ∃ (p : ℕ → CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ n ≤ (F.tower.history (ind n)).time i.succ →
          GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
      ∀ {C1' C2' : ℝ} {Ctime' : ℝ≥0}, Cs ≤ C1' → Cs ≤ C2' → Ctime₀ ≤ Ctime' →
      ∀ {j : ∀ n, Fin (F.tower.history (ind n)).eventCount} {t : ℕ → ℝ},
      (∀ n, (F.tower.history (ind n)).time (j n).castSucc < t n) →
      (∀ n, t n < (F.tower.history (ind n)).time (j n).succ) →
      (∀ n, (F.tower.history (ind n)).EventSlabsDerivative C (Q n) (j n).castSucc) →
      (∀ n, ((F.tower.history (ind n)).toHistory.event (j n)).incoming.DerivativeBoundBefore
        C (Q n) (t n)) →
      ∀ {yG : ∀ n, ((F.tower.history (ind n)).stage (j n).castSucc).Carrier}
        {Kh : ℕ → ObservedHistory.{u}}, Kh = (fun n => (F.tower.history (ind n)).toHistory) →
      ∀ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier),
        (∀ n, (σ n : ℝ) = t n) → (∀ n, HEq (y n) (yG n)) →
        (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' (σ n) (y n)) →
      ∀ n, ¬ ∃ (i : Fin (F.tower.history (ind n)).eventCount)
          (hi : T₀ n ≤ (F.tower.history (ind n)).time i.succ)
          (hl : i.succ ≤ (j n).castSucc)
          (A : BackwardPointTrace (F.tower.history (ind n)).toHistory i.succ (j n).castSucc hl
            (yG n))
          (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex)
          (x : standardCapWindow (p n).modelRadius),
          A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
            ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
            t n - (F.tower.history (ind n)).time i.succ ≤
              θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨Ct₀, Cs, hCt₀, hCs, hall⟩ := RetainedCoreHistory.hnotK_of_capWindow_seq.{u} hε hε'
  refine ⟨Ct₀, Cs, hCt₀, hCs, fun C θ hθ P g F q hanti hP5L hδq records ind Q hQ => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, hCb, -, hζ, hδ, hdiag⟩ := hall C hθ
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  have hCb' : ∀ n : ℕ, 0 < min (Cb n) (1 / ((n : ℝ) + 1) ^ 2) ∧
      min (Cb n) (1 / ((n : ℝ) + 1) ^ 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
    fun n => ⟨lt_min (hCb n) (by positivity), min_le_right _ _⟩
  obtain ⟨Tmin, hT⟩ := diagonalPack_of_lateKdata (H := F.tower.history) (q := q)
    (fun n => min (Cb n) (1 / ((n : ℝ) + 1) ^ 2)) Rn ζ δ₀ m₀ hCb' hζ hδ ha₀ Q hP5L hδq hanti
  refine ⟨Tmin, fun T₀ hT₀ => ?_⟩
  obtain ⟨p, recordsK, hcan, hδF, hacc, hrad, hord, hbirth, hbirthA⟩ := hT T₀ hT₀ ind
  refine ⟨p, recordsK, fun {C1' C2' Ctime'} hC1 hC2 hCt {j t} hjt htj hder hcur {yG Kh} hKh σ y
    hσ hyG hsel => ?_⟩
  exact hdiag hC1 hC2 hCt (K := fun n => F.tower.history (ind n)) hjt htj (Q := Q) (T₀ := T₀)
    (p := p) (pF := fun _ => q) (recordsK := recordsK) (fun n i => records (ind n) i)
    (a₀ := a₀) (fun n x => hHI (ind n) x) hcan hδF hacc hrad hord hQ hder hcur
    (fun n i hi b _ _ => (le_max_left _ 1).trans ((hbirth n i hi b).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _)
        ((recordsK n i hi).static b).neck.scale_pos.le)))
    (fun n i hi b _ _ => hbirthA n i hi b) hKh σ y hσ hyG hsel

end DifferentialGeometry.RicciFlow.Surgery.Topology
