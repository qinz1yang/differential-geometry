module

public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulAngles
public import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PartialDiffeomorph

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem image_riemannianClosedBall_eq_of_isometric_on_compact_ball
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
      simpa only [ENNReal.ofReal_one, one_mul] using hle
    exact hle'.trans hx
  · intro y hy
    obtain ⟨hyt, hx⟩ := symm_mem_riemannianClosedBall_of_metric_lower h g F p hr
      (show (0 : ℝ) < 1 by norm_num) (by simpa using hbuffer) hcpt hsource hlower y hy
    exact ⟨F.symm y, by simpa only [one_mul] using hx, F.right_inv' hyt⟩

theorem image_riemannianBall_eq_of_isometric_on_compact_ball
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph I I N M ∞) (p : N)
    {R r : ℝ} (hr : 0 < r) (hbuffer : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf h p R))
    (hsource : riemannianClosedBallOf h p R ⊆ F.source)
    (hmetric : ∀ x ∈ riemannianClosedBallOf h p R, ∀ v : TangentSpace I x,
      g.inner (F x) (mfderiv I I (F : N → M) x v)
        (mfderiv I I (F : N → M) x v) = h.inner x v v) :
    (F : N → M) '' riemannianBallOf h p r = riemannianBallOf g (F p) r := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hfin : riemannianEDistOf h p x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.le
    let d := (riemannianEDistOf h p x).toReal
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hdr : d < r := ENNReal.toReal_lt_of_lt_ofReal hx
    have hdeq : ENNReal.ofReal d = riemannianEDistOf h p x := ENNReal.ofReal_toReal hfin
    have hmem : x ∈ riemannianClosedBallOf h p d := by
      change riemannianEDistOf h p x ≤ ENNReal.ofReal d
      rw [hdeq]
    have hxmem : F x ∈ (F : N → M) '' riemannianClosedBallOf h p d := ⟨x, hmem, rfl⟩
    rw [image_riemannianClosedBall_eq_of_isometric_on_compact_ball h g F p hd
      (hdr.trans hbuffer) hcpt hsource hmetric] at hxmem
    exact hxmem.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdr)
  · intro y hy
    have hfin : riemannianEDistOf g (F p) y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy.le
    let d := (riemannianEDistOf g (F p) y).toReal
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hdr : d < r := (ENNReal.toReal_lt_of_lt_ofReal hy)
    have hdeq : ENNReal.ofReal d = riemannianEDistOf g (F p) y := ENNReal.ofReal_toReal hfin
    have hmem : y ∈ riemannianClosedBallOf g (F p) d := by
      change riemannianEDistOf g (F p) y ≤ ENNReal.ofReal d
      rw [hdeq]
    rw [← image_riemannianClosedBall_eq_of_isometric_on_compact_ball h g F p
      hd (hdr.trans hbuffer) hcpt hsource hmetric] at hmem
    obtain ⟨x, hx, hxy⟩ := hmem
    refine ⟨x, ?_, hxy⟩
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdr)

end DifferentialGeometry.PartialDiffeomorph

namespace DifferentialGeometry.Geometry

section Buffered

open _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N] [CompleteSpace N]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]

theorem buffered_embedding_of_complete (h : SmoothRiemannianMetric I N)
    (hEnorm : IsMetricNorm (I := I) (M := N) h) (g : SmoothRiemannianMetric I M)
    (j : PartialDiffeomorph I I N M ∞) (n : N) {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hsrc : riemannianClosedBallOf h n L ⊆ j.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf h n L, ∀ v : TangentSpace I z,
      (1 - lam) ^ 2 * h.inner z v v ≤
        g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf h n L, ∀ v : TangentSpace I z,
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        (1 + lam) ^ 2 * h.inner z v v) :
    riemannianBallOf g (j n) ((1 - lam) * L) ⊆ (j : N → M) '' riemannianBallOf h n L ∧
      ∀ x, riemannianEDistOf h n x < ENNReal.ofReal L →
        ENNReal.ofReal (1 - lam) * riemannianEDistOf h n x ≤ riemannianEDistOf g (j n) (j x) ∧
        riemannianEDistOf g (j n) (j x) ≤ ENNReal.ofReal (1 + lam) * riemannianEDistOf h n x := by
  have hball : riemannianClosedBallOf h n L = Metric.closedBall n L := by
    ext y
    change riemannianEDistOf h n y ≤ ENNReal.ofReal L ↔ y ∈ Metric.closedBall n L
    rw [riemannianEDistOf_eq_riemannianEDist h hEnorm, ← IsRiemannianManifold.out (I := I),
      edist_dist, ENNReal.ofReal_le_ofReal_iff hL.le, Metric.mem_closedBall, dist_comm]
  have hcpt : IsCompact (riemannianClosedBallOf h n L) := by
    rw [hball]
    exact DifferentialGeometry.Geometry.Topology.soul_isCompact_closedBall (I := I) h hEnorm n L
  exact ⟨riemannianBallOf_subset_image_ball_of_buffered h g j n hlam1 hcpt hsrc hlower,
    fun x hx => ⟨le_riemannianEDistOf_map_of_buffered h g j n hlam1 hcpt hsrc hlower hx,
      riemannianEDistOf_map_le_of_buffered h g j n hL hlam0 hsrc hupper hx⟩⟩

end Buffered

end DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

namespace DifferentialGeometry.Geometry.Collapse

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem closedBall_subset_ball {h : SmoothRiemannianMetric I N} {p : N} {R r : ℝ}
    (hR : 0 ≤ R) (hRr : R < r) :
    riemannianClosedBallOf h p R ⊆ riemannianBallOf h p r := fun _ hx =>
  lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hRr)).mpr hRr)

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem pos_of_mem_riemannianBallOf {h : SmoothRiemannianMetric I N} {p x : N} {r : ℝ}
    (hx : x ∈ riemannianBallOf h p r) : 0 < r :=
  ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hx)

omit [FiniteDimensional ℝ E] [T2Space N] [FiniteDimensional ℝ F] [T2Space M] in
theorem riemannianEDistOf_map_le_of_isometricOn (h : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {p : N} {r : ℝ}
    (hsource : riemannianBallOf h p r ⊆ Φ.source)
    (hmetric : ∀ x ∈ riemannianBallOf h p r, ∀ v : TangentSpace I x,
      g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) = h.inner x v v)
    {x : N} (hx : x ∈ riemannianBallOf h p r) :
    riemannianEDistOf g (Φ p) (Φ x) ≤ riemannianEDistOf h p x := by
  have hr : 0 < r := pos_of_mem_riemannianBallOf hx
  have hlt : riemannianEDistOf h p x < ENNReal.ofReal r := hx
  have hfin : riemannianEDistOf h p x ≠ ⊤ := ne_top_of_lt hlt
  have hdr : (riemannianEDistOf h p x).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hlt
  have hd0 : 0 ≤ (riemannianEDistOf h p x).toReal := ENNReal.toReal_nonneg
  set R : ℝ := ((riemannianEDistOf h p x).toReal + r) / 2 with hRdef
  have hRpos : 0 < R := by rw [hRdef]; linarith
  have hRr : R < r := by rw [hRdef]; linarith
  have hxR : riemannianEDistOf h p x < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr (by rw [hRdef]; linarith)
  have hsub := closedBall_subset_ball (h := h) (p := p) hRpos.le hRr
  have hle := Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball
    h g Φ p x hRpos one_pos (hsub.trans hsource)
    (fun z hz v => by rw [one_pow, one_mul, hmetric z (hsub hz) v]) hxR
  simpa only [_root_.ENNReal.ofReal_one, one_mul] using hle

omit [FiniteDimensional ℝ F] in
theorem mem_target_and_symm_mem_riemannianBallOf_of_isometricOn [CompactSpace N]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞) {p : N} {r : ℝ}
    (hsource : riemannianBallOf h p r ⊆ Φ.source)
    (hmetric : ∀ x ∈ riemannianBallOf h p r, ∀ v : TangentSpace I x,
      g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) = h.inner x v v)
    {y : M} (hy : y ∈ riemannianBallOf g (Φ p) r) :
    y ∈ Φ.target ∧ Φ.symm y ∈ riemannianBallOf h p r := by
  have hlt : riemannianEDistOf g (Φ p) y < ENNReal.ofReal r := hy
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
  have hfin : riemannianEDistOf g (Φ p) y ≠ ⊤ := ne_top_of_lt hlt
  set s : ℝ := (riemannianEDistOf g (Φ p) y).toReal with hsdef
  have hsr : s < r := ENNReal.toReal_lt_of_lt_ofReal hlt
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set R : ℝ := (s + r) / 2 with hRdef
  have hRpos : 0 < R := by rw [hRdef]; linarith
  have hRr : R < r := by rw [hRdef]; linarith
  have hsub := closedBall_subset_ball (h := h) (p := p) hRpos.le hRr
  have hcpt : IsCompact (riemannianClosedBallOf h p R) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf h p R).isCompact
  have hy' : y ∈ riemannianClosedBallOf g (Φ p) s := by
    change riemannianEDistOf g (Φ p) y ≤ ENNReal.ofReal s
    rw [hsdef, ENNReal.ofReal_toReal hfin]
  obtain ⟨ht, hball⟩ := DifferentialGeometry.PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower
    h g Φ p hs0 one_pos (by rw [one_mul, hRdef]; linarith) hcpt (hsub.trans hsource)
    (fun x hx v => by rw [one_pow, one_mul, hmetric x (hsub hx) v]) y hy'
  refine ⟨ht, ?_⟩
  rw [one_mul] at hball
  exact closedBall_subset_ball hs0 hsr hball

omit [FiniteDimensional ℝ E] [T2Space N] in
private theorem closedBall_subset_ball_of_mem_quarter {h : SmoothRiemannianMetric I N}
    {p x : N} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : r / 4 + ρ ≤ r)
    (hx : x ∈ riemannianBallOf h p (r / 4)) :
    riemannianClosedBallOf h x ρ ⊆ riemannianBallOf h p r := by
  intro z hz
  have hr : 0 < r / 4 := pos_of_mem_riemannianBallOf hx
  have hxz : riemannianEDistOf h x z ≤ ENNReal.ofReal ρ := hz
  have hpx : riemannianEDistOf h p x < ENNReal.ofReal (r / 4) := hx
  change riemannianEDistOf h p z < ENNReal.ofReal r
  calc riemannianEDistOf h p z ≤ riemannianEDistOf h p x + riemannianEDistOf h x z :=
        riemannianEDistOf_triangle h p x z
    _ < ENNReal.ofReal (r / 4) + ENNReal.ofReal ρ :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxz) hpx hxz
    _ = ENNReal.ofReal (r / 4 + ρ) := (ENNReal.ofReal_add hr.le hρ).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hρr

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Collapse

omit [FiniteDimensional ℝ F] in
theorem image_riemannianBallOf_eq_of_isometricOn [CompactSpace N]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞) {p : N} {r : ℝ}
    (hsource : riemannianBallOf h p r ⊆ Φ.source)
    (hmetric : ∀ x ∈ riemannianBallOf h p r, ∀ v : TangentSpace I x,
      g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) = h.inner x v v) :
    Φ '' riemannianBallOf h p r = riemannianBallOf g (Φ p) r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt (riemannianEDistOf_map_le_of_isometricOn h g Φ hsource hmetric hx) hx
  · intro y hy
    obtain ⟨ht, hball⟩ :=
      mem_target_and_symm_mem_riemannianBallOf_of_isometricOn h g Φ hsource hmetric hy
    exact ⟨Φ.symm y, hball, Φ.right_inv' ht⟩

omit [FiniteDimensional ℝ F] in
theorem riemannianEDistOf_map_eq_of_isometricOn [CompactSpace N]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞) {p : N} {r : ℝ}
    (hsource : riemannianBallOf h p r ⊆ Φ.source)
    (hmetric : ∀ x ∈ riemannianBallOf h p r, ∀ v : TangentSpace I x,
      g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) = h.inner x v v)
    {x y : N} (hx : x ∈ riemannianBallOf h p (r / 4)) (hy : y ∈ riemannianBallOf h p (r / 4)) :
    riemannianEDistOf g (Φ x) (Φ y) = riemannianEDistOf h x y := by
  have hr4 : 0 < r / 4 := pos_of_mem_riemannianBallOf hx
  have hr : 0 < r := by linarith only [hr4]
  have hsub : riemannianClosedBallOf h p (7 * r / 8) ⊆ riemannianBallOf h p r :=
    closedBall_subset_ball (by linarith only [hr]) (by linarith only [hr])
  have hx' : x ∈ riemannianClosedBallOf h p (r / 4) :=
    le_of_lt (show riemannianEDistOf h p x < ENNReal.ofReal (r / 4) from hx)
  have hy' : y ∈ riemannianClosedBallOf h p (r / 4) :=
    le_of_lt (show riemannianEDistOf h p y < ENNReal.ofReal (r / 4) from hy)
  have hle : riemannianEDistOf g (Φ x) (Φ y) ≤ riemannianEDistOf h x y := by
    have h0 := Metric.Comparison.edistOf_map_le_of_metric_upper_on_buffered_ball
      h g Φ p x y hr4.le (by linarith only [hr]) one_pos (hsub.trans hsource)
      (fun z hz v => by rw [one_pow, one_mul, hmetric z (hsub hz) v]) hx' hy'
    simpa only [_root_.ENNReal.ofReal_one, one_mul] using h0
  refine le_antisymm hle ?_
  have hxy : riemannianEDistOf h x y < ENNReal.ofReal (r / 2) := by
    have hxp : riemannianEDistOf h x p < ENNReal.ofReal (r / 4) := by
      rw [riemannianEDistOf_comm]
      exact hx
    calc riemannianEDistOf h x y ≤ riemannianEDistOf h x p + riemannianEDistOf h p y :=
          riemannianEDistOf_triangle h x p y
      _ < ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) :=
          ENNReal.add_lt_add hxp hy
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_add hr4.le hr4.le]
          congr 1
          ring
  have hglt : riemannianEDistOf g (Φ x) (Φ y) < ENNReal.ofReal (r / 2) := lt_of_le_of_lt hle hxy
  have hfin : riemannianEDistOf g (Φ x) (Φ y) ≠ ⊤ := ne_top_of_lt hglt
  set s : ℝ := (riemannianEDistOf g (Φ x) (Φ y)).toReal with hsdef
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsr : s < r / 2 := ENNReal.toReal_lt_of_lt_ofReal hglt
  have hsubx : riemannianClosedBallOf h x (5 * r / 8) ⊆ riemannianBallOf h p r :=
    closedBall_subset_ball_of_mem_quarter (by linarith only [hr]) (by linarith only [hr]) hx
  have hcpt : IsCompact (riemannianClosedBallOf h x (5 * r / 8)) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf h x _).isCompact
  have hΦy : Φ y ∈ riemannianClosedBallOf g (Φ x) s := by
    change riemannianEDistOf g (Φ x) (Φ y) ≤ ENNReal.ofReal s
    rw [hsdef, ENNReal.ofReal_toReal hfin]
  obtain ⟨-, hball⟩ := DifferentialGeometry.PartialDiffeomorph.symm_mem_riemannianClosedBall_of_metric_lower
    h g Φ x hs0 one_pos (by rw [one_mul]; linarith only [hsr, hr]) hcpt (hsubx.trans hsource)
    (fun z hz v => by rw [one_pow, one_mul, hmetric z (hsubx hz) v]) (Φ y) hΦy
  have hyx : y ∈ riemannianBallOf h p r := closedBall_subset_ball hr4.le (by linarith only [hr]) hy'
  have hyy : Φ.symm (Φ y) = y := Φ.left_inv' (hsource hyx)
  rw [hyy, one_mul] at hball
  change riemannianEDistOf h x y ≤ ENNReal.ofReal s at hball
  rwa [hsdef, ENNReal.ofReal_toReal hfin] at hball

omit [FiniteDimensional ℝ F] in
theorem image_riemannianBallOf_of_isometricOnOpen [CompactSpace N]
    (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) :
    Φ '' riemannianBallOf g₁ p r = riemannianBallOf h₁ (Φ p) r :=
  image_riemannianBallOf_eq_of_isometricOn g₁ h₁ Φ (hball.trans hSs)
    (fun x hx v => (hiso x (hball hx) v v).symm)

omit [FiniteDimensional ℝ F] in
theorem riemannianEDistOf_of_isometricOnOpen [CompactSpace N]
    (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) {x y : N}
    (hx : x ∈ riemannianBallOf g₁ p (r / 4)) (hy : y ∈ riemannianBallOf g₁ p (r / 4)) :
    riemannianEDistOf h₁ (Φ x) (Φ y) = riemannianEDistOf g₁ x y :=
  riemannianEDistOf_map_eq_of_isometricOn g₁ h₁ Φ (hball.trans hSs)
    (fun z hz v => (hiso z (hball hz) v v).symm) hx hy

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N] [T2Space M] in
theorem scaleMetric_isometricOn (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {c : ℝ} (hc : 0 < c) :
    ∀ x ∈ S, ∀ v w : TangentSpace I x,
      (scaleMetric c hc g₁).inner x v w =
        (scaleMetric c hc h₁).inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
  intro x hx v w
  rw [scaleMetric_inner, scaleMetric_inner, hiso x hx v w]

end DifferentialGeometry.Geometry

end
