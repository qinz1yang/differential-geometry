module

public import DifferentialGeometry.Geometry.Geodesic.CompleteGeodesic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
public import DifferentialGeometry.Geometry.Geodesic.ParallelNormal

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Geodesic

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_unit_speed_geodesic_parallel_frame_in_ball
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p x : M) {R ρ : ℝ} {j : ℕ} (hρ : 0 < ρ)
    (hx : riemannianEDistOf (I := I) g p x <
      ENNReal.ofReal (2 * R - ((j + 1 : ℕ) : ℝ) * ρ))
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i m, g.inner x (e i) (e m) = if i = m then 1 else 0)
    (a : Fin (Module.finrank ℝ E)) :
    ∃ (γ : ℝ → M)
      (P : Fin (Module.finrank ℝ E) → (s : ℝ) → TangentSpace I (γ s)),
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      γ 0 = x ∧
      (∀ i, P i 0 = e i) ∧
      Equation.IsGeodesic (I := I) g γ ∧
      (∀ s ∈ Icc (0 : ℝ) ρ,
        ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s ∧
        Equation.HasGeodesicEquationAt (I := I) g γ s ∧
        mfderiv 𝓘(ℝ, ℝ) I γ s 1 = P a s) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) ρ,
        DifferentiableAt ℝ (chartRepAt (I := I) γ (P i) s) s) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) ρ,
        covDerivAlong (I := I) g γ (P i) s = 0) ∧
      (∀ i m, ∀ s ∈ Icc (0 : ℝ) ρ,
        g.inner (γ s) (P i s) (P m s) = if i = m then 1 else 0) ∧
      (∀ s ∈ Icc (0 : ℝ) ρ,
        riemannianEDistOf (I := I) g p (γ s) <
          ENNReal.ofReal (2 * R - (j : ℝ) * ρ)) := by
  classical
  have hv : g.inner x (e a) (e a) = 1 := by
    simpa using he a a
  obtain ⟨Γ, hΓsm, hΓgeo, hΓ0, hΓv, hdist⟩ :=
    DifferentialGeometry.Geometry.Geodesic.exists_complete_unit_geodesic
      (I := I) g hcomplete x (e a) hv
  have hΓ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) Γ :=
    hΓsm.of_le (by exact_mod_cast le_top)
  obtain ⟨P, hP0, hPdiff, hPpar, hPON⟩ :=
    DifferentialGeometry.Geometry.Connection.ParallelTransport.exists_parallel_frame_on_Icc
      (I := I) g Γ (U := univ) (a := 0) (b := ρ) hΓ2.contMDiffOn
      isOpen_univ hρ.le (by simp) e (by
        intro i m
        rw [hΓ0]
        exact he i m)
  have hPvel : ∀ s ∈ Icc (0 : ℝ) ρ,
      P a s = mfderiv 𝓘(ℝ, ℝ) I Γ s 1 := by
    intro s hs
    have hP0a : P a 0 = mfderiv 𝓘(ℝ, ℝ) I Γ 0 1 :=
      (hP0 a).trans hΓv.symm
    have hEq := parallel_field_eq_section (I := I) g Γ hΓ2 hρ (P a)
      (mfderiv 𝓘(ℝ, ℝ) I Γ 0 1) hP0a
      (fun t ht => hPdiff a t ht) (fun t ht => hPpar a t ht)
    have hVel := parallelTransportSection_velocity (I := I) g Γ hΓsm hρ
      (fun t ht => hΓgeo t)
    exact (hEq s hs).trans (hVel s hs)
  have hdist' : ∀ s ∈ Icc (0 : ℝ) ρ,
      riemannianEDistOf (I := I) g p (Γ s) <
        ENNReal.ofReal (2 * R - (j : ℝ) * ρ) := by
    intro s hs
    have hpos : 0 < 2 * R - ((j + 1 : ℕ) : ℝ) * ρ := by
      have h0 : 0 < ENNReal.ofReal (2 * R - ((j + 1 : ℕ) : ℝ) * ρ) :=
        lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ riemannianEDistOf (I := I) g p x) hx
      exact (ENNReal.ofReal_pos.mp h0)
    have h2 := hdist s hs.1
    have hne : riemannianEDistOf (I := I) g x (Γ s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have h3 : riemannianEDistOf (I := I) g p (Γ s) <
        ENNReal.ofReal (2 * R - ((j + 1 : ℕ) : ℝ) * ρ) + ENNReal.ofReal s :=
      calc riemannianEDistOf (I := I) g p (Γ s)
          ≤ riemannianEDistOf (I := I) g p x +
            riemannianEDistOf (I := I) g x (Γ s) :=
            riemannianEDistOf_triangle (I := I) g _ _ _
        _ < _ := ENNReal.add_lt_add_of_lt_of_le hne hx h2
    rw [← ENNReal.ofReal_add hpos.le hs.1] at h3
    refine h3.trans_le (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    nlinarith [hs.2]
  refine ⟨Γ, P, hΓsm, hΓ0, hP0, hΓgeo, ?_, hPdiff, hPpar, (fun i m s hs => hPON s hs i m), hdist'⟩
  intro s hs
  exact ⟨hΓ2.contMDiffAt, hΓgeo s, (hPvel s hs).symm⟩

end DifferentialGeometry.Geometry.Geodesic
