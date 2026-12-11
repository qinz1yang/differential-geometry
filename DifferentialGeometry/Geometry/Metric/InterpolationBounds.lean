module

public import DifferentialGeometry.Geometry.Metric.GeodesicInterpolation
public import DifferentialGeometry.Geometry.Metric.NeighborhoodRetraction
public import DifferentialGeometry.Geometry.Metric.ShortGeodesicBounds
public import DifferentialGeometry.Topology.MetricSpace.Geodesic

public section

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M] [PreconnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in

theorem exists_geodesicInterpolation_ambient_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin n) → M),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      (∀ x, r (e x) = x) ∧
      ∃ (ρ C : ℝ≥0) (O : Set (ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))),
        let F := fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
          geodesicInterpolation g (r p.2.1) (r p.2.2) p.1
        0 < ρ ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
          𝓘(ℝ, E) ∞ F O ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
          riemannianEDistOf g x y ≤ (ρ : ℝ≥0∞) →
            (t, (e x, e y)) ∈ O ∧
            ∀ v : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
              Real.sqrt (g.inner (F (t, (e x, e y)))
                (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
                  𝓘(ℝ, E) F (t, (e x, e y)) v)
                (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
                  𝓘(ℝ, E) F (t, (e x, e y)) v)) ≤ C * ‖v‖ := by
  obtain ⟨n, e, r, U, he, _, _, hU, heU, hr, hleft⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  refine ⟨n, e, r, he, hleft, ?_⟩
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : DiscreteTopology M := ChartedSpace.discreteTopology E M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    let q : M := Classical.choice ‹Nonempty M›
    have hconst : geodesicInterpolation g = fun _ _ _ => q := by
      funext x y t
      exact Subsingleton.elim _ _
    refine ⟨1, 0, univ, ?_⟩
    dsimp only
    rw [hconst]
    refine ⟨zero_lt_one, isOpen_univ, contMDiffOn_const, fun _ _ _ _ _ => ⟨mem_univ _, ?_⟩⟩
    intro v
    rw [mfderiv_const]
    change Real.sqrt (g.inner q (0 : E) 0) ≤ 0 * ‖v‖
    simp only [map_zero, Real.sqrt_zero, zero_mul, le_refl]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
    have hG : geodesicInterpolation g = shortGeodesic g hg := by
      funext x y t
      simp only [geodesicInterpolation, dite_eq_right hdim]
      rfl
    erw [hG]
    exact exists_ambientShortGeodesic_bound g hg he.continuous hU heU hr hleft

omit [Nonempty M] in
theorem riemannianEDistOf_geodesicInterpolation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x y : M}
    (h : riemannianEDistOf g x y ≠ ⊤) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianEDistOf g (geodesicInterpolation g x y s) (geodesicInterpolation g x y t) =
      ENNReal.ofReal |s - t| * riemannianEDistOf g x y := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : DiscreteTopology M := ChartedSpace.discreteTopology E M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    simp only [geodesicInterpolation, dite_eq_left hdim, riemannianEDistOf_self, mul_zero]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    let hg : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
    set v : TangentSpace 𝓘(ℝ, E) x := minimizingLog g hg x y with hv
    set γ : ℝ → M := intrinsicGeodesic (I := 𝓘(ℝ, E)) g hg x v with hγ
    set r : ℝ := (riemannianEDistOf g x y).toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hshort (u : ℝ) : geodesicInterpolation g x y u = γ u := by
      have h1 : geodesicInterpolation g x y u = shortGeodesic g hg x y u := by
        simp only [geodesicInterpolation, dite_eq_right hdim]
        rfl
      rw [h1, shortGeodesic_eq_exp, expMapIntrinsic_def, intrinsicGeodesic_smul]
    have hγ0 : γ 0 = x := intrinsicGeodesic_zero (I := 𝓘(ℝ, E)) g hg x v
    have hgeo1 : intrinsicGeodesic (I := 𝓘(ℝ, E)) g hg x v 1 = y := minimizingLog_exp g hg h
    have hnorm : Real.sqrt (g.inner x v v) = r := minimizingLog_norm g hg h
    have hup (u w : ℝ) (huw : u ≤ w) :
        riemannianEDistOf g (γ u) (γ w) ≤ ENNReal.ofReal (r * (w - u)) := by
      have hle := Exponential.intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v huw
      rw [hnorm] at hle
      exact hle
    have hlow (u w : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (huw : u ≤ w) :
        ENNReal.ofReal (r * (w - u)) ≤ riemannianEDistOf g (γ u) (γ w) := by
      have hAu := Exponential.intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v
        (s := 0) (t := u) hu.1
      rw [intrinsicGeodesic_zero, hnorm, sub_zero] at hAu
      have hBw := Exponential.intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hg x v
        (s := w) (t := 1) hw.2
      rw [hgeo1, hnorm] at hBw
      have ht1 : riemannianEDistOf g x y ≤
          riemannianEDistOf g x (γ u) + riemannianEDistOf g (γ u) y :=
        riemannianEDistOf_triangle g x (γ u) y
      have ht2 : riemannianEDistOf g (γ u) y ≤
          riemannianEDistOf g (γ u) (γ w) + riemannianEDistOf g (γ w) y :=
        riemannianEDistOf_triangle g (γ u) (γ w) y
      have hle : riemannianEDistOf g x y ≤ ENNReal.ofReal (r * u) +
          (riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (1 - w))) := by
        refine ht1.trans ?_
        refine (add_le_add hAu ?_)
        exact ht2.trans (add_le_add le_rfl hBw)
      rw [← ENNReal.ofReal_toReal h] at hle
      have hadd : ENNReal.ofReal (r * u) +
          (riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (1 - w))) =
          riemannianEDistOf g (γ u) (γ w) + ENNReal.ofReal (r * (u + (1 - w))) := by
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg hr0 hu.1) (mul_nonneg hr0 (sub_nonneg.mpr hw.2))]
        ac_rfl
      rw [hadd] at hle
      have hsub := (tsub_le_iff_right).mpr hle
      rw [← ENNReal.ofReal_sub r (mul_nonneg hr0 (by linarith [hu.1, hw.2]))] at hsub
      have harg : r - r * (u + (1 - w)) = r * (w - u) := by ring
      rwa [harg] at hsub
    let L : ℝ≥0 := ⟨r, hr0⟩
    have hγlip : LipschitzOnWith L γ (Icc (0 : ℝ) 1) := by
      intro u hu v hv
      change riemannianEDistOf g (γ u) (γ v) ≤ (L : ℝ≥0∞) * edist u v
      rcases le_total u v with huv | hvu
      · calc
          riemannianEDistOf g (γ u) (γ v) ≤ ENNReal.ofReal (r * (v - u)) := hup u v huv
          _ = (L : ℝ≥0∞) * edist u v := by
            rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv)]
            have hL : (L : ℝ≥0∞) = ENNReal.ofReal r :=
              (ENNReal.ofReal_coe_nnreal (p := L)).symm
            rw [hL, ENNReal.ofReal_mul hr0]
            ring_nf
      · have h := hup v u hvu
        rw [riemannianEDistOf_comm g (γ u) (γ v)]
        calc
          riemannianEDistOf g (γ v) (γ u) ≤ ENNReal.ofReal (r * (u - v)) := h
          _ = (L : ℝ≥0∞) * edist u v := by
            rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]
            have hL : (L : ℝ≥0∞) = ENNReal.ofReal r :=
              (ENNReal.ofReal_coe_nnreal (p := L)).symm
            rw [hL, ENNReal.ofReal_mul hr0]
    have hγ1 : γ 1 = y := by simpa only [hγ] using hgeo1
    have hxyE : edist x y = (L : ℝ≥0∞) := by
      change riemannianEDistOf g x y = (L : ℝ≥0∞)
      have hL : (L : ℝ≥0∞) = ENNReal.ofReal r :=
        (ENNReal.ofReal_coe_nnreal (p := L)).symm
      rw [hL]
      exact (ENNReal.ofReal_toReal h).symm
    have hminE : ∀ t ∈ Icc (0 : ℝ) 1,
        edist x (γ t) = ENNReal.ofReal (t * (L : ℝ)) ∧
        edist (γ t) y = ENNReal.ofReal ((1 - t) * (L : ℝ)) := by
      intro t ht
      constructor
      · change riemannianEDistOf g x (γ t) = ENNReal.ofReal (t * (L : ℝ))
        have hupper : riemannianEDistOf g x (γ t) ≤ ENNReal.ofReal (t * (L : ℝ)) := by
          have h := hup 0 t (by linarith [ht.1])
          rw [hγ0, sub_zero] at h
          rw [show (L : ℝ) = r by rfl]
          simpa [mul_comm] using h
        have hlower : ENNReal.ofReal (t * (L : ℝ)) ≤ riemannianEDistOf g x (γ t) := by
          have h := hlow 0 t ⟨le_rfl, by norm_num⟩ ht (by linarith [ht.1])
          rw [hγ0, sub_zero] at h
          rw [show (L : ℝ) = r by rfl]
          simpa [mul_comm] using h
        exact le_antisymm hupper hlower
      · change riemannianEDistOf g (γ t) y = ENNReal.ofReal ((1 - t) * (L : ℝ))
        have hupper : riemannianEDistOf g (γ t) y ≤ ENNReal.ofReal ((1 - t) * (L : ℝ)) := by
          have h := hup t 1 ht.2
          rw [hγ1] at h
          rw [show (L : ℝ) = r by rfl]
          simpa [mul_comm] using h
        have hlower : ENNReal.ofReal ((1 - t) * (L : ℝ)) ≤ riemannianEDistOf g (γ t) y := by
          have h := hlow t 1 ht ⟨by norm_num, le_rfl⟩ ht.2
          rw [hγ1] at h
          rw [show (L : ℝ) = r by rfl]
          simpa [mul_comm] using h
        exact le_antisymm hupper hlower
    have hcore := Metric.edist_of_minimizing_geodesic (x := x) (y := y) (γ := γ) (L := L)
      hxyE hγlip hminE
    rw [hshort s, hshort t]
    change edist (γ s) (γ t) = ENNReal.ofReal |s - t| * riemannianEDistOf g x y
    rw [hcore s hs t ht]
    rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul (abs_nonneg (s - t))]
    congr 1

end DifferentialGeometry.Geometry
