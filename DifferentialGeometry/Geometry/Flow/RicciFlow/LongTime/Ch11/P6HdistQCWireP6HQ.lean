import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.HdistCondAnySeedC11G3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SepTnP6SN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CondBridgeP6CD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ShallowBcadCP6BC

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Reindex

theorem exists_shift_forall_of_eventually_P6HQ {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∃ N : ℕ, ∀ m : ℕ, P (m + N) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  exact ⟨N, fun m => hN (m + N) (Nat.le_add_left N m)⟩

theorem eventually_of_shift_P6HQ {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ m in atTop, P (m + N)) :
    ∀ᶠ n in atTop, P n := by
  rw [← Filter.map_add_atTop_eq_nat N]
  exact Filter.eventually_map.2 h

theorem strictMono_shiftSub_P6HQ {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) :
    StrictMono (fun m => φ (m + N) - N) := by
  intro a b hab
  have h1 : a + N ≤ φ (a + N) := hφ.id_le (a + N)
  have h2 : φ (a + N) < φ (b + N) := hφ (by omega)
  change φ (a + N) - N < φ (b + N) - N
  omega

theorem map_eq_map_shift_P6HQ {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) :
    map φ atTop = map (fun m => m + N) (map (fun m => φ (m + N) - N) atTop) := by
  rw [Filter.map_map]
  have hfun : ((fun m => m + N) ∘ fun m => φ (m + N) - N) = φ ∘ fun m => m + N := by
    funext m
    have h1 : m + N ≤ φ (m + N) := hφ.id_le (m + N)
    change φ (m + N) - N + N = φ (m + N)
    omega
  rw [hfun, ← Filter.map_map, Filter.map_add_atTop_eq_nat]

theorem eventually_map_of_shift_P6HQ {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) {P Q : ℕ → Prop}
    (h : (∀ᶠ m in map (fun m => φ (m + N) - N) atTop, P (m + N)) →
      ∀ᶠ m in map (fun m => φ (m + N) - N) atTop, Q (m + N))
    (hP : ∀ᶠ n in map φ atTop, P n) : ∀ᶠ n in map φ atTop, Q n := by
  rw [map_eq_map_shift_P6HQ hφ N] at hP ⊢
  exact Filter.eventually_map.2 (h (Filter.eventually_map.1 hP))

end Reindex

section Main

theorem hdistQC_of_C11G3_eventually_P6HQ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (t : ℕ → ℝ),
      (∀ᶠ n in atTop, (K n).time (j n).castSucc < t n) →
      (∀ᶠ n in atTop, t n < (K n).time (j n).succ) →
    ∀ (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
      (R r L : ℕ → ℝ) (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
      (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
      (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory
        ((K n).toHistory.activeStage (aSeed n)) ((K n).toHistory.activeStage (Tn n))
        ((K n).toHistory.activeStage_mono (haT n)) (pT n)),
      (∀ᶠ n in atTop, (σ n : ℝ) ≤ t n) →
      (∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ)) →
      (∀ᶠ n in atTop, 2 * r n ^ 2 < (Tn n : ℝ)) →
      (∀ᶠ n in atTop, 0 < R n) → Tendsto L atTop atTop →
      (∀ᶠ n in atTop,
        DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n)) →
      (∀ᶠ n in atTop, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ᶠ n in atTop, ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
        (x : ((K n).toHistory.stageAt τ').Carrier),
        InFixedHamiltonIveyRegion
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ') (a₀ + τ') x) →
    ∀ (q : ℕ → CutoffParameters) (T₀ : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (q n)),
      (∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ᶠ n in atTop, (q n).modelAccuracy ≤ ε₀) → (∀ᶠ n in atTop, 2 ≤ (q n).modelOrder) →
      (∀ᶠ n in atTop, StandardCap.transitionEnd + 10 < (q n).modelRadius) →
      (∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
        ∀ (i : Fin (K n).eventCount) (_hij : i.val < (j n).val) (hi : T₀ n ≤ (K n).time i.succ) b,
          (σ n : ℝ) - T / R n < (K n).time i.succ →
          2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - T / R n) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
                ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  obtain ⟨ε₀, hε₀, hC⟩ := hdistC_of_traced_anySeed_C11G3.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K j t hjt htj σ y R r L Tn aSeed haT hsT has pT seedTrace hσt hhalf htime hR hL
    hsmall hclock hRr a₀ ha₀ hpin q T₀ recordsK hcan hacc hord hrad hsep hT₀ φ hφ D T Kc hD hT
    hKc htr
  obtain ⟨N, hN⟩ := exists_shift_forall_of_eventually_P6HQ (hjt.and (htj.and (hσt.and
    (hhalf.and (htime.and (hsmall.and (hclock.and (hpin.and (hcan.and (hacc.and
    (hord.and hrad)))))))))))
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine eventually_map_of_shift_P6HQ hφ N (fun h => ?_) htr
  exact hC (fun n => K (n + N)) (fun n => j (n + N)) (fun n => t (n + N)) (fun n => (hN n).1)
    (fun n => (hN n).2.1) (fun n => σ (n + N)) (fun n => y (n + N)) (fun n => R (n + N))
    (fun n => r (n + N)) (fun n => L (n + N)) (fun n => Tn (n + N)) (fun n => aSeed (n + N))
    (fun n => haT (n + N)) (fun n => hsT (n + N)) (fun n => has (n + N)) (fun n => pT (n + N))
    (fun n => seedTrace (n + N)) (fun n => (hN n).2.2.1) (fun n => (hN n).2.2.2.1)
    (fun n => (hN n).2.2.2.2.1) (hsh.eventually hR) (hL.comp hsh)
    (fun n => (hN n).2.2.2.2.2.1) (fun n => (hN n).2.2.2.2.2.2.1) (hRr.comp hsh) ha₀
    (fun n => (hN n).2.2.2.2.2.2.2.1) (fun n => q (n + N)) (fun n => T₀ (n + N))
    (fun n => recordsK (n + N)) (fun n => (hN n).2.2.2.2.2.2.2.2.1)
    (fun n => (hN n).2.2.2.2.2.2.2.2.2.1) (fun n => (hN n).2.2.2.2.2.2.2.2.2.2.1)
    (fun n => (hN n).2.2.2.2.2.2.2.2.2.2.2) (fun T hT C hC => hsh.eventually (hsep T hT C hC))
    (fun T hT => hsh.eventually (hT₀ T hT)) (fun m => φ (m + N) - N)
    (strictMono_shiftSub_P6HQ hφ N) D T Kc hD hT hKc h

theorem eventually_modelAccuracy_le_P6HQ {p : ℕ → CutoffParameters}
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ n in atTop, (p n).modelAccuracy ≤ ε₀ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε₀)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (hacc n).trans ?_
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < (N : ℝ) * ε₀ := (div_lt_iff₀ hε₀).1 hN
  have h2 : (N : ℝ) * ε₀ ≤ n * ε₀ := mul_le_mul_of_nonneg_right hn' hε₀.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem eventually_modelRadius_gt_P6HQ {p : ℕ → CutoffParameters}
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) :
    ∀ᶠ n in atTop, StandardCap.transitionEnd + 10 < (p n).modelRadius := by
  obtain ⟨N, hN⟩ := exists_nat_gt (StandardCap.transitionEnd + 10)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith [hrad n]

theorem eventually_two_le_modelOrder_P6HQ {p : ℕ → CutoffParameters}
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder) : ∀ᶠ n in atTop, 2 ≤ (p n).modelOrder :=
  Eventually.of_forall fun n => le_trans (Nat.le_add_left 2 n) (hord n)

theorem sepWK_of_smallAtTn_eventually_P6HQ {K : ℕ → RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {s t Tn r R ρn : ℕ → ℝ}
    (hjt : ∀ᶠ n in atTop, (K n).time (j n).castSucc < t n) (htT : ∀ᶠ n in atTop, t n ≤ Tn n)
    (hhalf : ∀ᶠ n in atTop, Tn n - r n ^ 2 / 2 ≤ s n)
    (htime : ∀ᶠ n in atTop, 2 * r n ^ 2 < Tn n)
    (hRpos : ∀ᶠ n in atTop, 0 < R n) (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hsel4 : ∀ᶠ n in atTop, R n ≤ (ρn n ^ 2)⁻¹)
    (hδ : ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
      (K n).time i.succ ∈ Icc (Tn n / 2) (Tn n) →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (hsm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
      (K n).time i.succ ∈ Icc (Tn n / 2) (Tn n) → ∀ (hi : T₀ n ≤ (K n).time i.succ) h,
        (recordsK n i hi).nominalRadius h ≤ ε * ρn n) :
    ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (_hij : i.val < (j n).val) (hi : T₀ n ≤ (K n).time i.succ) b,
        s n - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale := by
  obtain ⟨N, hN⟩ := exists_shift_forall_of_eventually_P6HQ (hjt.and (htT.and (hhalf.and
    (htime.and (hRpos.and hsel4)))))
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  intro T hT C hC
  refine eventually_of_shift_P6HQ N ?_
  exact sepWK_of_smallAtTn_P6SN (K := fun n => K (n + N)) (j := fun n => j (n + N))
    (T₀ := fun n => T₀ (n + N)) (p := fun n => p (n + N)) (fun n => recordsK (n + N))
    (s := fun n => s (n + N)) (t := fun n => t (n + N)) (Tn := fun n => Tn (n + N))
    (r := fun n => r (n + N)) (R := fun n => R (n + N)) (ρn := fun n => ρn (n + N))
    (fun n => (hN n).1) (fun n => (hN n).2.1) (fun n => (hN n).2.2.1) (fun n => (hN n).2.2.2.1)
    (fun n => (hN n).2.2.2.2.1) (hRr.comp hsh) (fun n => (hN n).2.2.2.2.2)
    (hsh.eventually hδ) (fun ε hε => hsh.eventually (hsm ε hε)) T hT C hC

theorem hdistQC_of_C11G3_sepTn_eventually_P6HQ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (t : ℕ → ℝ),
      (∀ᶠ n in atTop, (K n).time (j n).castSucc < t n) →
      (∀ᶠ n in atTop, t n < (K n).time (j n).succ) →
    ∀ (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
      (R r L : ℕ → ℝ) (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
      (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
      (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory
        ((K n).toHistory.activeStage (aSeed n)) ((K n).toHistory.activeStage (Tn n))
        ((K n).toHistory.activeStage_mono (haT n)) (pT n)),
      (∀ᶠ n in atTop, (σ n : ℝ) ≤ t n) →
      (∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ)) →
      (∀ᶠ n in atTop, 2 * r n ^ 2 < (Tn n : ℝ)) →
      (∀ᶠ n in atTop, 0 < R n) → Tendsto L atTop atTop →
      (∀ᶠ n in atTop,
        DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) (r n)) →
      (∀ᶠ n in atTop, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ᶠ n in atTop, ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
        (x : ((K n).toHistory.stageAt τ').Carrier),
        InFixedHamiltonIveyRegion
          ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ') (a₀ + τ') x) →
    ∀ (q : ℕ → CutoffParameters) (T₀ : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (q n)),
      (∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ᶠ n in atTop, (q n).modelAccuracy ≤ ε₀) → (∀ᶠ n in atTop, 2 ≤ (q n).modelOrder) →
      (∀ᶠ n in atTop, StandardCap.transitionEnd + 10 < (q n).modelRadius) →
    ∀ ρn : ℕ → ℝ, (∀ᶠ n in atTop, t n ≤ (Tn n : ℝ)) →
      (∀ᶠ n in atTop, R n ≤ (ρn n ^ 2)⁻¹) →
      (∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
        (K n).time i.succ ∈ Icc ((Tn n : ℝ) / 2) (Tn n) →
        (q n).recenterConstant * (q n).delta ((K n).time i.succ) ≤ 1 / 2) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount),
        (K n).time i.succ ∈ Icc ((Tn n : ℝ) / 2) (Tn n) → ∀ (hi : T₀ n ≤ (K n).time i.succ) h,
          (recordsK n i hi).nominalRadius h ≤ ε * ρn n) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - T / R n) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
                ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
                ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                  ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  obtain ⟨ε₀, hε₀, hG⟩ := hdistQC_of_C11G3_eventually_P6HQ.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro K j t hjt htj σ y R r L Tn aSeed haT hsT has pT seedTrace hσt hhalf htime hR hL
    hsmall hclock hRr a₀ ha₀ hpin q T₀ recordsK hcan hacc hord hrad ρn htT hsel4 hδ hsm hT₀
  exact hG K j t hjt htj σ y R r L Tn aSeed haT hsT has pT seedTrace hσt hhalf htime hR hL
    hsmall hclock hRr ha₀ hpin q T₀ recordsK hcan hacc hord hrad
    (sepWK_of_smallAtTn_eventually_P6HQ recordsK (s := fun n => (σ n : ℝ))
      (Tn := fun n => (Tn n : ℝ)) hjt htT hhalf htime hR hRr hsel4 hδ hsm) hT₀

end Main

section Consumers

end Consumers

end DifferentialGeometry.RicciFlow.Surgery.Topology
