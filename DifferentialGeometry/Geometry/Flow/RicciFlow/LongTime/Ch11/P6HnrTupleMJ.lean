import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HnotPrefixProdHNF
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilHnRCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6DrvResJ10JP

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hnotPackEx_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) :
    ∃ (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Nf n) ∧ (∀ n, 0 < ζ n) ∧ (∀ n : ℕ, ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, StandardCap.transitionEnd + 11 ≤ Rn n) ∧
      (∀ n, 0 < δ₀ n) ∧ (∀ n : ℕ, δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
    ∀ {C1' C2' : ℝ} {Ctime' : ℝ≥0}, DifferentialGeometry.RicciFlow.LongTime.csSeq_CH2.{u} ε ≤ C1' →
      DifferentialGeometry.RicciFlow.LongTime.csSeq_CH2.{u} ε ≤ C2' → DifferentialGeometry.RicciFlow.LongTime.ctSeq_CH2.{u} ε ≤ Ctime' →
    ∀ {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount}
      (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon),
      (∀ n, (K n).time (j n).castSucc < (σ n : ℝ)) → (∀ n, (σ n : ℝ) < (K n).time (j n).succ) →
    ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℕ → ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) → (∀ n, 0 < Q n) →
      (∀ n, (K n).EventSlabsDerivative Ctd (Q n) (j n).castSucc) →
      (∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore Ctd (Q n) (σ n)) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        (σ n : ℝ) - (K n).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        Nf n * Q n ≤ ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        (σ n : ℝ) - (K n).time i.succ ≤
          (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
    ∀ (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
      {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}, (∀ n, HEq (y n) (yG n)) →
      (∀ n, ¬ (K n).toHistory.HasSpatialCanonicalTimeControl ε C1' C2' Ctime' (σ n) (y n)) →
    ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  have hX := RetainedCoreHistory.hnotK_seq_a0_HNF.{u} hε hε'
  have e1 : DifferentialGeometry.RicciFlow.LongTime.csSeq_CH2.{u} ε =
      Classical.choose (Classical.choose_spec hX) := by
    unfold DifferentialGeometry.RicciFlow.LongTime.csSeq_CH2; rw [dite_eq_left ⟨hε, hε'⟩]
  have e2 : DifferentialGeometry.RicciFlow.LongTime.ctSeq_CH2.{u} ε = Classical.choose hX := by
    unfold DifferentialGeometry.RicciFlow.LongTime.ctSeq_CH2; rw [dite_eq_left ⟨hε, hε'⟩]
  obtain ⟨-, -, hall⟩ := Classical.choose_spec (Classical.choose_spec hX)
  obtain ⟨Cb, Rn0, ζ0, δ0, m0, hCb, hRn0, hζ0, hδ0, hprod⟩ :=
    hall Ctd (θ := fun n => 1 - 1 / ((n : ℝ) + 2)) RetainedCoreHistory.thetaCap_lt_one_HNF
  have hte : (0 : ℝ) < StandardCap.transitionEnd + 11 := by
    have := StandardCap.transitionEnd_pos
    linarith
  refine ⟨fun n => (Cb n)⁻¹, fun n => min (ζ0 n) (1 / ((n : ℝ) + 1)),
    fun n => max (Rn0 n) (max ((n : ℝ) + 1) (StandardCap.transitionEnd + 11)),
    fun n => min (δ0 n) (1 / ((n : ℝ) + 1)), fun n => max (m0 n) (n + 2),
    fun n => inv_pos.mpr (hCb n), fun n => lt_min (hζ0 n) (by positivity),
    fun n => min_le_right _ _,
    fun n => (le_max_left _ _).trans (le_max_right _ _),
    fun n => (le_max_right _ _).trans (le_max_right _ _),
    fun n => lt_min (hδ0 n) (by positivity), fun n => min_le_right _ _,
    fun n => le_max_right _ _, ?_⟩
  intro C1' C2' Ctime' h1 h2 h3 K j σ hjt htj Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδ hacc
    hrad hord hQ hD1 hD2 hbirth hbirthA y yG hyG hsel
  rw [e1] at h1 h2
  rw [e2] at h3
  exact hprod h1 h2 h3 σ hjt htj recordsF hHI hcanK
    (fun n i hi => (hδ n i hi).trans (min_le_left _ _))
    (fun n => (hacc n).trans (min_le_left _ _))
    (fun n => (le_max_left _ _).trans (hrad n))
    (fun n => (le_max_left _ _).trans (hord n)) hQ hD1 hD2
    (fun n i hi b hl hage => (inv_mul_le_iff₀ (hCb n)).mp (hbirth n i hi b hl hage))
    hbirthA y hyG hsel

def hnotNf_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℝ :=
  Classical.choose (hnotPackEx_MJ.{u} hε hε' Ctd)

def hnotζ_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (hnotPackEx_MJ.{u} hε hε' Ctd))

def hnotRn_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (hnotPackEx_MJ.{u} hε hε' Ctd)))

def hnotδ_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (hnotPackEx_MJ.{u} hε hε' Ctd))))

def hnotm_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) : ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (hnotPackEx_MJ.{u} hε hε' Ctd)))))

theorem hnotPack_spec_MJ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) (Ctd : ℝ≥0) :
    (∀ n, 0 < hnotNf_MJ.{u} hε hε' Ctd n) ∧ (∀ n, 0 < hnotζ_MJ.{u} hε hε' Ctd n) ∧
      (∀ n : ℕ, hnotζ_MJ.{u} hε hε' Ctd n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ hnotRn_MJ.{u} hε hε' Ctd n) ∧
      (∀ n : ℕ, StandardCap.transitionEnd + 11 ≤ hnotRn_MJ.{u} hε hε' Ctd n) ∧
      (∀ n, 0 < hnotδ_MJ.{u} hε hε' Ctd n) ∧
      (∀ n : ℕ, hnotδ_MJ.{u} hε hε' Ctd n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, n + 2 ≤ hnotm_MJ.{u} hε hε' Ctd n) := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hnotPackEx_MJ.{u} hε hε' Ctd)))))
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
