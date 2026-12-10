module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphBalls
public import DifferentialGeometry.Topology.Diffeomorph.Partial

public section

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.Geometry.Metric

theorem infDist_le_of_local_match {X : Type*} {X' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] {x : X} {x' : X'} {S : Set X} {S' : Set X'}
    {r : ℝ} (hS : infDist x S < r) (hne : S.Nonempty)
    (h : ∀ y ∈ S, dist x y < r → ∃ y' ∈ S', dist x' y' = dist x y) :
    infDist x' S' ≤ infDist x S := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).mp (lt_min hc hS)
  obtain ⟨y', hy', hd⟩ := h y hy (hxy.trans_le (min_le_right _ _))
  calc infDist x' S' ≤ dist x' y' := infDist_le_dist_of_mem hy'
    _ = dist x y := hd
    _ < c := hxy.trans_le (min_le_left _ _)

theorem infDist_eq_of_local_match {X : Type*} {X' : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] {x : X} {x' : X'} {S : Set X} {S' : Set X'}
    {r : ℝ} (hS : infDist x S < r) (hS' : infDist x' S' < r) (hne : S.Nonempty)
    (hne' : S'.Nonempty)
    (h₁ : ∀ y ∈ S, dist x y < r → ∃ y' ∈ S', dist x' y' = dist x y)
    (h₂ : ∀ y' ∈ S', dist x' y' < r → ∃ y ∈ S, dist x y = dist x' y') :
    infDist x S = infDist x' S' :=
  le_antisymm (infDist_le_of_local_match hS' hne' h₂)
    (infDist_le_of_local_match hS hne h₁)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

theorem image_ball_eq_of_ball_isometry {M M' : Type*} [MetricSpace M] [MetricSpace M']
    (φ : M' → M) {j' : M'} {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hdist : ∀ x ∈ ball j' R, ∀ y ∈ ball j' R, dist (φ x) (φ y) = dist x y)
    (himage : φ '' ball j' R = ball (φ j') R) :
    φ '' ball j' r = ball (φ j') r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [Metric.ball_eq_empty.mpr le_rfl, image_empty, Metric.ball_eq_empty.mpr le_rfl]
  have hR : 0 < R := lt_of_lt_of_le hrpos hrR
  have hj'R : j' ∈ ball j' R := mem_ball_self hR
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, hdist x (ball_subset_ball hrR hx) j' hj'R]
    exact hx
  · intro y hy
    have hyR : y ∈ ball (φ j') R := ball_subset_ball hrR hy
    rw [← himage] at hyR
    obtain ⟨x, hxR, rfl⟩ := hyR
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball, ← hdist x hxR j' hj'R]
    exact hy

theorem infDist_eq_of_ball_isometry {M M' : Type*} [MetricSpace M] [MetricSpace M']
    (φ : M' → M) (ρ' : M' → ℝ) (hρ' : ∀ y, 0 < ρ' y)
    {j' : M'} {a R β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {S : Set M} {S' : Set M'}
    (hdist : ∀ x ∈ ball j' R, ∀ y ∈ ball j' R, dist (φ x) (φ y) = dist x y)
    (himage : φ '' ball j' R = ball (φ j') R)
    (hbudget : ∀ y ∈ ball j' (3 * a), 3 * a + β⁻¹ * ρ' y ≤ R)
    (htrans : ∀ y ∈ ball j' (3 * a), (y ∈ S' ↔ φ y ∈ S))
    (hj : j' ∈ closure S') (x' : M') (hx : x' ∈ ball j' a) :
    infDist x' (closure S') = infDist (φ x') (closure S) := by
  rw [infDist_closure, infDist_closure]
  have hj3 : j' ∈ ball j' (3 * a) := mem_ball_self (by positivity)
  have hRb3 : 3 * a < R := by
    have h1 := hbudget j' hj3
    have h2 : 0 < β⁻¹ * ρ' j' := mul_pos (inv_pos.mpr hβ) (hρ' j')
    linarith
  have hjR : j' ∈ ball j' R := mem_ball_self (by linarith)
  have h3R : ∀ y ∈ ball j' (3 * a), y ∈ ball j' R := fun y hy => ball_subset_ball hRb3.le hy
  obtain ⟨y0, hy0S, hy0⟩ := Metric.mem_closure_iff.mp hj a ha
  have hxj : dist x' j' < a := hx
  have hy0j : dist y0 j' < a := by rw [dist_comm]; exact hy0
  have hy03 : y0 ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hx3 : x' ∈ ball j' (3 * a) := by rw [mem_ball]; linarith
  have hxy0 : dist x' y0 < 2 * a := by
    calc dist x' y0 ≤ dist x' j' + dist j' y0 := dist_triangle _ _ _
      _ < a + a := add_lt_add hxj hy0
      _ = 2 * a := by ring
  have hφy0 : φ y0 ∈ S := (htrans y0 hy03).mp hy0S
  have hdxy0 : dist (φ x') (φ y0) = dist x' y0 := hdist x' (h3R x' hx3) y0 (h3R y0 hy03)
  refine DifferentialGeometry.Geometry.Metric.infDist_eq_of_local_match (r := 2 * a)
    ((infDist_le_dist_of_mem hy0S).trans_lt hxy0)
    ((infDist_le_dist_of_mem hφy0).trans_lt (hdxy0 ▸ hxy0)) ⟨y0, hy0S⟩ ⟨φ y0, hφy0⟩ ?_ ?_
  · intro y' hy'S hxy'
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball]
      calc dist y' j' ≤ dist y' x' + dist x' j' := dist_triangle _ _ _
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy' hxj
        _ = 3 * a := by ring
    exact ⟨φ y', (htrans y' hy'3).mp hy'S, hdist x' (h3R x' hx3) y' (h3R y' hy'3)⟩
  · intro y hyS hxy
    have hyj : y ∈ ball (φ j') R := by
      rw [mem_ball]
      calc dist y (φ j') ≤ dist y (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist y (φ x') + dist x' j' := by rw [hdist x' (h3R x' hx3) j' hjR]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ ≤ R := by linarith
    rw [← himage] at hyj
    obtain ⟨y', hy'R, rfl⟩ := hyj
    have hy'3 : y' ∈ ball j' (3 * a) := by
      rw [mem_ball, ← hdist y' hy'R j' hjR]
      calc dist (φ y') (φ j') ≤ dist (φ y') (φ x') + dist (φ x') (φ j') := dist_triangle _ _ _
        _ = dist (φ y') (φ x') + dist x' j' := by rw [hdist x' (h3R x' hx3) j' hjR]
        _ < 2 * a + a := by rw [dist_comm]; exact add_lt_add hxy hxj
        _ = 3 * a := by ring
    exact ⟨y', (htrans y' hy'3).mpr hyS, (hdist x' (h3R x' hx3) y' hy'R).symm⟩

namespace LocalIsometry

open scoped _root_.Manifold _root_.ContDiff _root_.ENNReal

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}

omit [SigmaCompactSpace M] in
theorem subtypeVal_symm_isometry (O : TopologicalSpace.Opens M)
    (i : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel O M ∞) (hi : ∀ q : O, i q = q) :
    ∀ z ∈ i.symm.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (g.restrictOpen O).inner (i.symm z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel i.symm z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel i.symm z w) =
        g.inner z v w := by
  intro z hz v w
  have hval : ((i.symm z : O) : M) = z := (hi _).symm.trans (i.right_inv' hz)
  have hd : ∀ u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z, mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel i.symm z u = u := by
    intro u
    have hloc : (fun q => ((i.symm q : O) : M)) =ᶠ[nhds z] id :=
      Filter.eventuallyEq_of_mem (i.open_target.mem_nhds hz) fun q hq =>
        (hi _).symm.trans (i.right_inv' hq)
    have hcomp := mfderiv_comp z
      (hasMFDerivAt_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) O (i.symm z)).mdifferentiableAt
      (i.symm.mdifferentiableAt (by decide) hz)
    rw [mfderiv_subtype_val] at hcomp
    have h1 : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun q => ((i.symm q : O) : M)) z u = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel i.symm z u :=
      DFunLike.congr_fun hcomp u
    rw [hloc.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  rw [SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
  generalize ((i.symm z : O) : M) = a at hval ⊢
  subst hval
  rfl

end LocalIsometry

namespace LocalIsometry

section IsometricBalls

open scoped _root_.Manifold _root_.ContDiff _root_.ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private theorem image_riemannianClosedBall_eq_of_isometric_on_compact_ball_lift
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph I I N M ∞) (p : N)
    {R r : ℝ} (hr : 0 ≤ r) (hbuffer : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf h p R))
    (hsource : riemannianClosedBallOf h p R ⊆ F.source)
    (hmetric : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      g.inner (F x) (mfderiv I I (F : N → M) x v)
        (mfderiv I I (F : N → M) x v) = h.inner x v v) :
    (F : N → M) '' riemannianClosedBallOf h p r = riemannianClosedBallOf g (F p) r := by
  have hR : 0 < R := hr.trans_lt hbuffer
  have hlower : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      h.inner x v v ≤ (1 : ℝ) ^ 2 *
        g.inner (F x) (mfderiv I I (F : N → M) x v)
          (mfderiv I I (F : N → M) x v) := by
    intro x hx v
    rw [one_pow, one_mul, hmetric x hx v]
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hxR : riemannianEDistOf h p x < ENNReal.ofReal R :=
      lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hbuffer)
    have hle :=
      Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball
        h g F p x hR (show (0 : ℝ) < 1 by norm_num) hsource
        (fun z hz v => by rw [one_pow, one_mul, hmetric z hz v]) hxR
    change riemannianEDistOf g (F p) (F x) ≤ ENNReal.ofReal r
    have hle' : riemannianEDistOf g (F p) (F x) ≤ riemannianEDistOf h p x := by
      simpa only [_root_.ENNReal.ofReal_one, one_mul] using hle
    exact hle'.trans hx
  · intro y hy
    obtain ⟨hyt, hx⟩ := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower h g F p hr
      (show (0 : ℝ) < 1 by norm_num) (by simpa using hbuffer) hcpt hsource hlower y hy
    exact ⟨F.symm y, by simpa only [one_mul] using hx, F.right_inv' hyt⟩

end IsometricBalls

section WitnessTransport

open scoped _root_.Manifold _root_.ContDiff _root_.ENNReal

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricDistance_le_of_isometryOn_lift (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {x : N} {R : ℝ} (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) {y : N} (hy : y ∈ e.source)
    (hyR : e y ∈ riemannianBallOf g (e x) R) :
    Neck.metricDistance h x y ≤ Neck.metricDistance g (e x) (e y) := by
  have hlt : riemannianEDistOf g (e x) (e y) < ENNReal.ofReal R := hyR
  have hfin : riemannianEDistOf g (e x) (e y) ≠ ⊤ := ne_top_of_lt hlt
  have hd : 0 ≤ Neck.metricDistance g (e x) (e y) := ENNReal.toReal_nonneg
  have hdR : Neck.metricDistance g (e x) (e y) < R := ENNReal.toReal_lt_of_lt_ofReal hlt
  have hmem : e y ∈ riemannianClosedBallOf g (e x) (Neck.metricDistance g (e x) (e y)) := by
    change riemannianEDistOf g (e x) (e y) ≤ ENNReal.ofReal (Neck.metricDistance g (e x) (e y))
    rw [Neck.metricDistance, ENNReal.ofReal_toReal hfin]
  rw [← image_riemannianClosedBall_eq_of_isometric_on_compact_ball_lift
    h g e x hd hdR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)] at hmem
  obtain ⟨y', hy', hyy⟩ := hmem
  have hy's : y' ∈ e.source := hsrc (riemannianClosedBallOf_mono h x hdR.le hy')
  have hyy' : y' = y :=
    DifferentialGeometry.Topology.Diffeomorph.PartialDiffeomorph.partialDiffeomorph_injOn_of_subset_source_lift e (subset_refl e.source) hy's hy hyy
  subst hyy'
  exact ENNReal.toReal_le_of_le_ofReal hd hy'

end WitnessTransport

end LocalIsometry

end DifferentialGeometry.Geometry.Metric
