import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

section Margins

variable (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

omit [ConnectedSpace W.Carrier] in
theorem distanceToBoundary_ne_top_of_bcp04a_BCG2 {p : W.Carrier} {r n : ℝ}
    (hbcp : n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
      (distanceToBoundary W g p).toReal / r) :
    distanceToBoundary W g p ≠ ⊤ := by
  intro htop
  rw [htop, ENNReal.toReal_top] at hbcp
  simp at hbcp

theorem ofReal_lt_of_near_level_BCG2
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (a p : W.pieceInterior ⊤) {ρa c m C n : ℝ} (hρa : 0 < ρa) (hc : 0 ≤ c) (hm : 0 < m)
    (hCn : (c + 3) * C ≤ m * n)
    (hbcp : n * (distanceToBoundary W g a).toReal / ((distanceToBoundary W g a).toReal + 3) <
      (distanceToBoundary W g a).toReal / ρa)
    (hp : ENNReal.ofReal (c + m) ≤ distanceToBoundary W g p)
    (hap : riemannianEDistOf ĝ a p < ENNReal.ofReal (C * ρa)) :
    ENNReal.ofReal c < distanceToBoundary W g a := by
  by_contra hca
  have hDa : distanceToBoundary W g a ≤ ENNReal.ofReal c := not_lt.mp hca
  have htop : distanceToBoundary W g a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDa
  set d := (distanceToBoundary W g a).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdc : d ≤ c := by
    rw [hd, ← ENNReal.ofReal_le_ofReal_iff hc, ENNReal.ofReal_toReal htop]
    exact hDa
  have hdpos : 0 < d := by
    by_contra hd0'
    have hd00 : d = 0 := le_antisymm (not_lt.mp hd0') hd0
    rw [hd00] at hbcp
    simp at hbcp
  have hnρ : n * ρa < d + 3 := by
    rw [div_lt_div_iff₀ (by linarith) hρa] at hbcp
    nlinarith
  have hCρ : C * ρa < m := by
    by_cases hC : C ≤ 0
    · nlinarith
    have hCpos : 0 < C := lt_of_not_ge hC
    have hn : 0 < n := by
      by_contra hn0
      have : m * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.mp hn0)
      nlinarith
    have h1 : C * (n * ρa) < C * (c + 3) := mul_lt_mul_of_pos_left (by linarith) hCpos
    nlinarith
  have : Nonempty (W.pieceInterior ⊤) := ⟨a⟩
  have hdist := (riemannianEDistOf_val_le_completion_BDRY1 W g ĝ hle a p).trans_lt hap
  have htri := distanceToBoundary_le_add W g p.val a.val
  rw [riemannianEDistOf_comm] at htri
  have hlt : distanceToBoundary W g p < ENNReal.ofReal (c + m) := by
    calc distanceToBoundary W g p ≤ distanceToBoundary W g a + riemannianEDistOf g a.val p.val :=
          htri
      _ < ENNReal.ofReal c + ENNReal.ofReal m :=
          ENNReal.add_lt_add_of_le_of_lt htop hDa
            (hdist.trans_le (ENNReal.ofReal_le_ofReal hCρ.le))
      _ = ENNReal.ofReal (c + m) := by rw [← ENNReal.ofReal_add hc hm.le]
  exact (lt_irrefl _) (hp.trans_lt hlt)

theorem margin_level_completion_BCG2
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Δ n : ℝ} (hΔn : 23 * Δ ≤ 15 * n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p) :
    letI := inducedMetricSpace ĝ
    ∀ p ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 35 ≤ distanceToBoundary W g x}, ∀ a,
      dist a p < Δ * ρ a →
        a ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x} := by
  let _ := inducedMetricSpace ĝ
  intro p hp a hap
  obtain ⟨s, hs, hsD⟩ := exists_pos_ofReal_le_distanceToBoundary_BDRY1 W g a
  have hDa : 0 < distanceToBoundary W g a := (ENNReal.ofReal_pos.mpr hs).trans_le hsD
  have hvz : riemannianEDistOf ĝ a p < ENNReal.ofReal (Δ * ρ a) := by
    rw [inducedMetricSpace_hmetric ĝ a p]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hap
  refine ofReal_lt_of_near_level_BCG2 W g ĝ hle a p (hρ a) (by norm_num : (0 : ℝ) ≤ 20)
    (by norm_num : (0 : ℝ) < 15) (by linarith) (hbcp a hDa) ?_ hvz
  have h35 : (20 : ℝ) + 15 = 35 := by norm_num
  rw [h35]
  exact hp

theorem ofReal_lt_of_near_centre_BCG2
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (a x : W.pieceInterior ⊤) {ρa c₀ c₁ C n : ℝ} (hρa : 0 < ρa) (hc₀ : 0 ≤ c₀) (hc01 : c₀ < c₁)
    (hCn : (c₁ + 3) * C ≤ (c₁ - c₀) * n)
    (hbcp : n * (distanceToBoundary W g a).toReal / ((distanceToBoundary W g a).toReal + 3) <
      (distanceToBoundary W g a).toReal / ρa)
    (ha : ENNReal.ofReal c₁ < distanceToBoundary W g a)
    (hax : riemannianEDistOf ĝ a x < ENNReal.ofReal (C * ρa)) :
    ENNReal.ofReal c₀ < distanceToBoundary W g x := by
  have htop := distanceToBoundary_ne_top_of_bcp04a_BCG2 W g hbcp
  set d := (distanceToBoundary W g a).toReal with hd
  have hdc : c₁ < d := by
    rw [hd]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mp ha
  have hnρ : n * ρa < d + 3 := by
    rw [div_lt_div_iff₀ (by linarith) hρa] at hbcp
    nlinarith
  have hC : 0 < C := by
    by_contra hC0
    have h0 : ENNReal.ofReal (C * ρa) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC0) hρa.le)
    rw [h0] at hax
    exact ENNReal.not_lt_zero hax
  have hn : 0 < n := by
    by_contra hn0
    have : (c₁ - c₀) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hn0)
    nlinarith
  have hCle : C ≤ n := by nlinarith
  have hCρ : C * ρa ≤ d - c₀ := by
    have h1 : C * (n * ρa) ≤ C * (d + 3) := mul_le_mul_of_nonneg_left hnρ.le hC.le
    have h2 : C * (d + 3) ≤ (d - c₀) * n := by nlinarith
    have h3 : n * (C * ρa) ≤ n * (d - c₀) := by nlinarith
    exact le_of_mul_le_mul_left h3 hn
  by_contra hx
  have hDx : distanceToBoundary W g x ≤ ENNReal.ofReal c₀ := not_lt.mp hx
  have hxtop : distanceToBoundary W g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDx
  have : Nonempty (W.pieceInterior ⊤) := ⟨a⟩
  have hdist := (riemannianEDistOf_val_le_completion_BDRY1 W g ĝ hle a x).trans_lt hax
  have htri := distanceToBoundary_le_add W g a.val x.val
  have hlt : distanceToBoundary W g a < ENNReal.ofReal d := by
    calc distanceToBoundary W g a ≤ distanceToBoundary W g x + riemannianEDistOf g a.val x.val :=
          htri
      _ < ENNReal.ofReal c₀ + ENNReal.ofReal (C * ρa) :=
          ENNReal.add_lt_add_of_le_of_lt hxtop hDx hdist
      _ = ENNReal.ofReal (c₀ + C * ρa) := by
          rw [← ENNReal.ofReal_add hc₀ (by positivity)]
      _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (by linarith)
  rw [hd, ENNReal.ofReal_toReal htop] at hlt
  exact (lt_irrefl _) hlt

theorem ball_subset_level_completion_BCG2
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Δ n : ℝ} (hΔn : 2300 * Δ ≤ n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p) :
    letI := inducedMetricSpace ĝ
    ∀ a ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 20 < distanceToBoundary W g x},
      ball a (1000 * Δ * ρ a) ⊆
        {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} := by
  let _ := inducedMetricSpace ĝ
  intro a ha x hx
  have hDa : 0 < distanceToBoundary W g a := lt_of_le_of_lt zero_le ha
  have hax : riemannianEDistOf ĝ a x < ENNReal.ofReal (1000 * Δ * ρ a) := by
    rw [inducedMetricSpace_hmetric ĝ a x]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr ?_
    rw [dist_comm]
    exact hx
  exact ofReal_lt_of_near_centre_BCG2 W g ĝ hle a x (hρ a) (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 20) (by linarith) (hbcp a hDa) ha hax

omit [ConnectedSpace W.Carrier] in
theorem ten_delta_scale_lt_third_BCG2 (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Δ n : ℝ}
    (hΔ : 0 ≤ Δ) (hΔn : 33 * Δ ≤ n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (q : W.Carrier) (hq : ENNReal.ofReal 35 ≤ distanceToBoundary W g q) :
    10 * Δ * ρ q < (distanceToBoundary W g q).toReal / 3 := by
  have hpos : 0 < distanceToBoundary W g q :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hq
  have h := hbcp q hpos
  have htop := distanceToBoundary_ne_top_of_bcp04a_BCG2 W g h
  set d := (distanceToBoundary W g q).toReal with hd
  have hd35 : 35 ≤ d := by
    rw [hd]
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hq
  have hρq := hρ q
  have hnρ : n * ρ q < d + 3 := by
    rw [div_lt_div_iff₀ (by linarith) hρq] at h
    nlinarith
  rcases hΔ.eq_or_lt with hΔ0 | hΔpos
  · rw [← hΔ0]
    linarith
  have hn : 0 < n := by linarith
  have h1 : 30 * Δ * (n * ρ q) ≤ 30 * Δ * (d + 3) :=
    mul_le_mul_of_nonneg_left hnρ.le (by positivity)
  have h2 : 30 * Δ * (d + 3) < d * n := by nlinarith
  have h3 : n * (30 * Δ * ρ q) < n * d := by nlinarith
  have h4 : 30 * Δ * ρ q < d := lt_of_mul_lt_mul_left h3 hn.le
  linarith

omit [ConnectedSpace W.Carrier] in
theorem replacement_level_of_third_BCG2 (ρ : W.Carrier → ℝ) {Δ : ℝ} (q p : W.Carrier)
    (hq : ENNReal.ofReal 35 ≤ distanceToBoundary W g q)
    (htop : distanceToBoundary W g q ≠ ⊤)
    (hthird : 10 * Δ * ρ q < (distanceToBoundary W g q).toReal / 3)
    (hqp : riemannianEDistOf g q p < ENNReal.ofReal (10 * Δ * ρ q)) :
    ENNReal.ofReal (70 / 3) < distanceToBoundary W g p := by
  set d := (distanceToBoundary W g q).toReal with hd
  have hd35 : 35 ≤ d := by
    rw [hd]
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hq
  by_contra hp
  have hDp : distanceToBoundary W g p ≤ ENNReal.ofReal (70 / 3) := not_lt.mp hp
  have hptop : distanceToBoundary W g p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDp
  have htri := distanceToBoundary_le_add W g q p
  have hlt : distanceToBoundary W g q < ENNReal.ofReal d := by
    calc distanceToBoundary W g q ≤ distanceToBoundary W g p + riemannianEDistOf g q p := htri
      _ < ENNReal.ofReal (70 / 3) + ENNReal.ofReal (d / 3) :=
          ENNReal.add_lt_add_of_le_of_lt hptop hDp
            (hqp.trans_le (ENNReal.ofReal_le_ofReal hthird.le))
      _ = ENNReal.ofReal (70 / 3 + d / 3) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]
      _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (by linarith)
  rw [hd, ENNReal.ofReal_toReal htop] at hlt
  exact (lt_irrefl _) hlt

omit [ConnectedSpace W.Carrier] in
theorem replacement_eligible_BCG2 (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Δ n : ℝ}
    (hΔ : 0 ≤ Δ) (hΔn : 33 * Δ ≤ n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (q p : W.Carrier) (hq : ENNReal.ofReal 35 ≤ distanceToBoundary W g q)
    (hqp : riemannianEDistOf g q p < ENNReal.ofReal (10 * Δ * ρ q)) :
    ENNReal.ofReal 20 < distanceToBoundary W g p := by
  have hpos : 0 < distanceToBoundary W g q :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hq
  have htop := distanceToBoundary_ne_top_of_bcp04a_BCG2 W g (hbcp q hpos)
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num : (20 : ℝ) ≤ 70 / 3))
    (replacement_level_of_third_BCG2 W g ρ q p hq htop
      (ten_delta_scale_lt_third_BCG2 W g ρ hρ hΔ hΔn hbcp q hq) hqp)

end Margins

end DifferentialGeometry.Geometry.Collapse
