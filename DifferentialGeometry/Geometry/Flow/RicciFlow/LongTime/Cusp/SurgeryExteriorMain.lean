module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorBoundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorLeftMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowMain
public import DifferentialGeometry.Topology.Order.IntervalSubgroupMonotonicity

public section

section

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem hmono_of_residual {L : LateCutFamily F K slices}
    (hresLeft : ∀ (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
      (q : Fin (E.truncation i).count) (x : Torus) (τ : Ici E.start),
      L.cores.start < τ.1 → ¬ NonSurgeryTime F.observation τ.1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : Ici E.start, τ.1 - ε < s.1 → s.1 < τ.1 →
        (FundamentalGroup.map (portLoopRegionMap E i q s.1 s.2) x).ker ≤
          (FundamentalGroup.map (portLoopRegionMap E i q τ.1 τ.2) x).ker)
    (hresBoundary : ∀ (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
      (q : Fin (E.truncation i).count) (x : Torus),
      ¬ L.cores.start < E.start →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : Ici E.start, s.1 < E.start + ε →
        (FundamentalGroup.map (portLoopRegionMap E i q s.1 s.2) x).ker =
          (FundamentalGroup.map (portLoopRegionMap E i q E.start le_rfl) x).ker)
    (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) {s t : ℝ} (hs : E.start ≤ s) (hst : s ≤ t) :
    (FundamentalGroup.map (portLoopRegionMap E i q s hs) x).ker ≤
      (FundamentalGroup.map (portLoopRegionMap E i q t (hs.trans hst)) x).ker := by
  classical
  let kr : ∀ r : ℝ, E.start ≤ r → Subgroup (FundamentalGroup Torus x) := fun r hr =>
    (FundamentalGroup.map (portLoopRegionMap E i q r hr) x).ker
  have hcs : L.cores.start ≤ E.start := E.after_cores
  have hball : ∀ (τ : Ici E.start) (P' : Ici E.start → Prop), (∀ᶠ r in 𝓝 τ, P' r) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r : Ici E.start, |r.1 - τ.1| < ε → P' r := by
    intro τ P' h
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, fun r hr => h (by rw [Subtype.dist_eq, Real.dist_eq]; exact hr)⟩
  have hL : ∀ (r : Ici E.start), E.start < r.1 → ∃ ε : ℝ, 0 < ε ∧ ∀ r' : Ici E.start,
      |r'.1 - r.1| < ε → kr r'.1 r'.2 ≤ kr r.1 r.2 := by
    intro r hr
    have hcr : L.cores.start < r.1 := lt_of_le_of_lt hcs hr
    by_cases hne : NonSurgeryTime F.observation r.1
    · exact hball r _ ((hlocal_nonSurgery E i q x r hcr hne).mono fun r' h => h.le)
    · obtain ⟨ε₁, hε₁, h₁⟩ := hlocal_right E i q x r hcr
      obtain ⟨ε₂, hε₂, h₂⟩ := hresLeft E i q x r hcr hne
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun r' hr' => ?_⟩
      rw [abs_lt] at hr'
      rcases le_or_gt r.1 r'.1 with h | h
      · exact (h₁ r' h (by linarith [hr'.2, min_le_left ε₁ ε₂])).le
      · exact h₂ r' (by linarith [hr'.1, min_le_right ε₁ ε₂]) h
  have hR : ∀ (r : Ici E.start), ∃ ε : ℝ, 0 < ε ∧ ∀ r' : Ici E.start, r.1 ≤ r'.1 →
      r'.1 < r.1 + ε → kr r'.1 r'.2 = kr r.1 r.2 := by
    intro r
    by_cases hcr : L.cores.start < r.1
    · exact hlocal_right E i q x r hcr
    · have hr : r.1 = E.start := le_antisymm (by linarith [not_lt.mp hcr, hcs]) r.2
      obtain ⟨ε, hε, h⟩ := hresBoundary E i q x (by intro hlt; exact hcr (by rw [hr]; exact hlt))
      refine ⟨ε, hε, fun r' _ h2 => ?_⟩
      have h3 := h r' (by linarith [h2, hr])
      have e : (⟨E.start, Set.mem_Ici.mpr le_rfl⟩ : Ici E.start) = r := Subtype.ext hr.symm
      have h4 : kr r.1 r.2 = kr E.start le_rfl := by subst e; rfl
      exact h3.trans h4.symm
  let K : ℝ → Subgroup (FundamentalGroup Torus x) := fun r =>
    if hr : E.start ≤ r then kr r hr else ⊥
  have hleftK : ∀ r ∈ Ioc s t, ∃ ε > 0, ∀ y ∈ Icc s t, |y - r| < ε → K y ≤ K r := by
    intro r hr
    have hrE : E.start < r := lt_of_le_of_lt hs hr.1
    obtain ⟨ε, hε, hle⟩ := hL ⟨r, hrE.le⟩ hrE
    refine ⟨ε, hε, fun y hy hyε => ?_⟩
    have hyE : E.start ≤ y := hs.trans hy.1
    have hKy : K y = kr y hyE := by simp only [K, dite_eq_left hyE]
    have hKr : K r = kr r hrE.le := by simp only [K, dite_eq_left hrE.le]
    rw [hKy, hKr]
    exact hle ⟨y, hyE⟩ hyε
  have hrightK : ∀ r ∈ Icc s t, ∃ ε > 0, ∀ y ∈ Icc s t, r ≤ y → y < r + ε → K y = K r := by
    intro r hr
    have hrE : E.start ≤ r := hs.trans hr.1
    obtain ⟨ε, hε, heq⟩ := hR ⟨r, hrE⟩
    refine ⟨ε, hε, fun y hy hry hyε => ?_⟩
    have hyE : E.start ≤ y := hs.trans hy.1
    have hKy : K y = kr y hyE := by simp only [K, dite_eq_left hyE]
    have hKr : K r = kr r hrE := by simp only [K, dite_eq_left hrE]
    rw [hKy, hKr]
    exact heq ⟨y, hyE⟩ hry hyε
  have hmain := DifferentialGeometry.Topology.monotone_of_local_right_eq_of_local_left_le
    hst hleftK hrightK
  have hsK : K s = kr s hs := by simp only [K, dite_eq_left hs]
  have htK : K t = kr t (hs.trans hst) := by simp only [K, dite_eq_left (hs.trans hst)]
  simpa only [hsK, htK] using hmain

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem hmono {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) {s t : ℝ} (hs : E.start ≤ s) (hst : s ≤ t) :
    (FundamentalGroup.map (portLoopRegionMap E i q s hs) x).ker ≤
      (FundamentalGroup.map (portLoopRegionMap E i q t (hs.trans hst)) x).ker :=
  hmono_of_residual (fun E i q x τ hτ hne => hresLeft E i q x τ hτ hne)
    (fun E i q x hb => hresBoundary E i q x hb) E i q x hs hst

theorem hpersist {L : LateCutFamily F K slices}
    (E' : PersistentCuspExterior L.cores) (i' : Fin L.cores.count)
    (q' : Fin (E'.truncation i').count) (loop : freeLoop Torus) :
    Topology.IsEmbedding loop →
    ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) →
    DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesic
      ((E'.truncation i').cusp q').torusMetric (loopLift loop) →
    (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) →
    (∃ φ' : C(Torus, ↥(E'.region E'.start)),
      (∀ z, (φ' z : (postStage F.observation E'.start).Carrier) =
        portLoopMap E' i' q' E'.start le_rfl z) ∧
      loopDegreeClass loop 1 ∈ (FundamentalGroup.map φ' (loop 0)).ker) →
    ∀ (t : ℝ) (ht : E'.start ≤ t),
      ∃ φt : C(Torus, ↥(E'.region t)),
        (∀ z, (φt z : (postStage F.observation t).Carrier) =
          portLoopMap E' i' q' t ht z) ∧
        loopDegreeClass loop 1 ∈ (FundamentalGroup.map φt (loop 0)).ker := by
  intro _ _ _ _ ⟨φ', hφ', hk⟩ t ht
  have hφeq : φ' = portLoopRegionMap E' i' q' E'.start le_rfl :=
    ContinuousMap.ext fun z => Subtype.ext (hφ' z)
  subst hφeq
  exact ⟨portLoopRegionMap E' i' q' t ht, fun z => rfl,
    hmono E' i' q' (loop 0) le_rfl ht hk⟩

end DifferentialGeometry.RicciFlow.LongTime
