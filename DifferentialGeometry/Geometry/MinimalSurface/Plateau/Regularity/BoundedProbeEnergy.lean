module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.ScalarProbes
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.IntrinsicEnergyPower
public import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocalWeakGradientPowerBound
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Locality

@[expose] public section

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_bounded_probe_truncated_ball_power_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (v : ℂ → M)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z))) :
    ∃ p δ A : ℝ, 0 < p ∧ p ≤ 2 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 ≤ A ∧
      ∀ (P : M → ℝ) (D : ℝ) (K : ℝ≥0), Continuous P → (∀ p, ‖P p‖ ≤ D) →
        (∀ p q, edist (P p) (P q) ≤ (K : ℝ≥0∞) * riemannianEDistOf g p q) →
        ∃ hw : DeGiorgi.MemW1pWitness 2
          (fun x => P (v (Complex.orthonormalBasisOneI.repr.symm x))) (ball 0 1),
          ∀ c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ ball c s,
              ‖hw.weakGrad x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * (A * s ^ p) := by
  obtain ⟨p, δ, A, hp, hp2, hδ, hδ8, hA, hdec⟩ :=
    exists_uniform_intrinsic_truncated_ball_power_bound g hregular γ hγ u hu hmin
      ψ hψ htrace hthird htwothird
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  have henergy (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B := hB (mem_range_self n)
  let B0 : ℝ := max B 0
  have hB0 : 0 ≤ B0 := le_max_right _ _
  have henergy0 (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B0 :=
    (henergy n).trans (le_max_left _ _)
  refine ⟨p, δ, A, hp, hp2, hδ, hδ8, hA, ?_⟩
  intro P D K hP hD hPLip
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let U : ℕ → EuclideanSpace ℝ (Fin 2) → M := fun n x => diskExtension (u n) (e x)
  let vV : EuclideanSpace ℝ (Fin 2) → M := fun x => v (e x)
  have hprobeLip : ∀ n, ∃ L : ℝ≥0, ∀ x y,
      edist (P (U n x)) (P (U n y)) ≤ (L : ℝ≥0∞) * edist x y := by
    intro n
    obtain ⟨L, hL⟩ := (hu n).2
    refine ⟨K * L, ?_⟩
    intro x y
    calc
      edist (P (U n x)) (P (U n y)) ≤
          (K : ℝ≥0∞) * riemannianEDistOf g (U n x) (U n y) := hPLip _ _
      _ ≤ (K : ℝ≥0∞) * ((L : ℝ≥0∞) * edist (e x) (e y)) :=
        mul_le_mul_right (diskExtension_riemannian_lipschitz g hL (e x) (e y)) _
      _ = (K : ℝ≥0∞) * ((L : ℝ≥0∞) * edist x y) := by
        rw [e.isometry.edist_eq]
      _ = ((K * L : ℝ≥0) : ℝ≥0∞) * edist x y := by
        rw [ENNReal.coe_mul, mul_assoc]
  have hpre : e ⁻¹' Metric.ball (0 : ℂ) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, e.norm_map]
  have hmp : MeasurePreserving e
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hh := e.measurePreserving.restrict_preimage
      (s := Metric.ball (0 : ℂ) 1) measurableSet_ball
    rwa [hpre] at hh
  have haeV : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Tendsto (fun n => U n x) atTop (𝓝 (vV x)) := by
    have h := hmp.quasiMeasurePreserving.ae hae
    simpa only [U, vV, Function.comp_apply] using h
  have himg : e '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_ball, dist_zero_right, e.norm_map] using hx
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simpa only [mem_ball, dist_zero_right, e.symm.norm_map] using hz
  have hBderiv : ∀ n, (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) ≤ 2 * (K : ℝ) ^ 2 * B0 := by
    intro n
    obtain ⟨L, hL⟩ := (hu n).2
    have h := integral_fderiv_probe_sq_le_disk_energy_on_subset
      (g := g) (u := u n) (P := P) (L := L) (K := K) hL hPLip
      (S := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (subset_refl _)
    have hdensity : (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z) = riemannianDiskEnergy g (u n) := by
      rw [riemannianDiskEnergy_eq_integral_of_eqOn_openDisk
        (g := g) (u := u n) (U := diskExtension (u n)) (fun z _ => rfl)]
    have hball : (∫ z in Metric.ball (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z) =
        ∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z := by
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.restrict_ball_eq_restrict_closedBall_complex (1 : ℝ)]
    calc
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) ≤
          2 * (K : ℝ) ^ 2 * ∫ z in e '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            diskMapEnergyDensity g (diskExtension (u n)) z := h
      _ = 2 * (K : ℝ) ^ 2 * ∫ z in Metric.ball (0 : ℂ) 1,
            diskMapEnergyDensity g (diskExtension (u n)) z := by rw [himg]
      _ = 2 * (K : ℝ) ^ 2 * ∫ z in Metric.closedBall (0 : ℂ) 1,
            diskMapEnergyDensity g (diskExtension (u n)) z := by rw [hball]
      _ = 2 * (K : ℝ) ^ 2 * riemannianDiskEnergy g (u n) := by rw [hdensity]
      _ ≤ 2 * (K : ℝ) ^ 2 * B0 :=
        mul_le_mul_of_nonneg_left (henergy0 n) (by positivity)
  have hlim : ∀ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ s : ℝ, 0 < s → s ≤ δ →
        liminf (fun n => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
          Metric.ball c s, ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) atTop ≤
          2 * (K : ℝ) ^ 2 * (A * s ^ p) := by
    intro c hc s hs hsδ
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.ball c s
    let T : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.closedBall (e c) s
    have hc' : e c ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall, dist_zero_right, e.norm_map] using hc
    have hsub : e '' S ⊆ T := by
      rintro _ ⟨x, hx, rfl⟩
      constructor
      · simpa only [mem_ball, dist_zero_right, e.norm_map] using hx.1
      · simpa only [mem_closedBall, e.isometry.dist_eq] using (mem_ball.mp hx.2).le
    have hTsub : T ⊆ Metric.closedBall (0 : ℂ) 1 :=
      inter_subset_left.trans ball_subset_closedBall
    have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension (u n)) z := by
      unfold diskMapEnergyDensity
      exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
        (metric_inner_self_nonneg g _ _)) (by norm_num)
    let a (n : ℕ) := ∫ z in e '' S, diskMapEnergyDensity g (diskExtension (u n)) z
    let b (n : ℕ) := ∫ z in T, diskMapEnergyDensity g (diskExtension (u n)) z
    have hab (n : ℕ) : a n ≤ b n := by
      obtain ⟨L, hL⟩ := (hu n).2
      exact setIntegral_mono_set ((integrable_diskMapEnergyDensity g hL).mono_set hTsub)
        (Eventually.of_forall (hnonneg n)) (Eventually.of_forall hsub)
    have ha0 : ∀ᶠ n in atTop, 0 ≤ a n :=
      Eventually.of_forall fun n => integral_nonneg (hnonneg n)
    have hbB (n : ℕ) : b n ≤ B0 := by
      obtain ⟨L, hL⟩ := (hu n).2
      exact (setIntegral_mono_set (integrable_diskMapEnergyDensity g hL)
        (Eventually.of_forall (hnonneg n)) (Eventually.of_forall hTsub)).trans (henergy0 n)
    have hablim : limsup a atTop ≤ limsup b atTop :=
      limsup_le_limsup (Eventually.of_forall hab)
        (isBoundedUnder_of_eventually_ge ha0).isCoboundedUnder_le
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hbB))
    have hbdec : limsup b atTop ≤ A * s ^ p := hdec (e c) hc' s hs hsδ
    have hderiv_le (n : ℕ) : (∫ x in S, ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) ≤
        2 * (K : ℝ) ^ 2 * a n := by
      obtain ⟨L, hL⟩ := (hu n).2
      have h := integral_fderiv_probe_sq_le_disk_energy_on_subset
        (g := g) (u := u n) (P := P) (L := L) (K := K) hL hPLip
        (S := S) (show S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 from inter_subset_left)
      change (∫ x in S, ‖fderiv ℝ
          (fun y => P (diskExtension (u n) (e y))) x‖ ^ 2) ≤
        2 * (K : ℝ) ^ 2 * a n
      simpa only [S, a] using h
    have hlow : liminf (fun n => ∫ x in S, ‖fderiv ℝ (P ∘ U n) x‖ ^ 2) atTop ≤
        limsup (fun n => 2 * (K : ℝ) ^ 2 * a n) atTop := by
      refine liminf_le_limsup_of_frequently_le
        (Eventually.frequently (Eventually.of_forall hderiv_le)) ?_ ?_
      · exact isBoundedUnder_of_eventually_ge
          (Eventually.of_forall fun n => integral_nonneg fun x => sq_nonneg _)
      · exact isBoundedUnder_of_eventually_le
          (Eventually.of_forall fun n =>
            mul_le_mul_of_nonneg_left ((hab n).trans (hbB n)) (by positivity))
    have hfac : limsup (fun n => 2 * (K : ℝ) ^ 2 * a n) atTop ≤
        2 * (K : ℝ) ^ 2 * limsup a atTop := by
      have h := limsup_mul_le (u := fun _ : ℕ => 2 * (K : ℝ) ^ 2) (v := a)
        (Eventually.frequently (Eventually.of_forall fun _ => by positivity))
        (isBoundedUnder_of_eventually_le
          (Eventually.of_forall fun _ => le_rfl))
        ha0
        (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hab n).trans (hbB n)))
      have hconst : limsup (fun _ : ℕ => 2 * (K : ℝ) ^ 2) atTop =
          2 * (K : ℝ) ^ 2 := by simp
      rw [hconst] at h
      exact h
    exact hlow.trans (hfac.trans (mul_le_mul_of_nonneg_left (hablim.trans hbdec) (by positivity)))
  obtain ⟨hw, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_memW1pWitness_probe_power_bound
      (X := M) hP hD hprobeLip haeV hBderiv hp hA hδ hlim
  refine ⟨hw, ?_⟩
  intro c hc s hs hsδ
  exact hbound c hc s hs hsδ

end DifferentialGeometry.Geometry

end

end
