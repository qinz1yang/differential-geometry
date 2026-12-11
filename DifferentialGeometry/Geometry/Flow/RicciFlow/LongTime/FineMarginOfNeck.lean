module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalizedStageTransfer

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_of_neck {eps C1 C2 alpha : ℝ}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) (hneck : ∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps (max C1 9) C2 x,
      W'.capTubeHasNeckChart alpha ∧ W'.HasMargins (1 / 20) ∧ W'.domain = W.domain := by
  obtain ⟨data, hdata⟩ := hneck
  set Q := metricScalarAt g x with hQdef
  have hQ : 0 < Q := W.Q_pos
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsmall : (10 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) data.neck.eps_pos).mpr
    (by linarith [data.neck.eps_small])
  have hdom : W.domain.carrier = data.neck.map '' (univ ×ˢ Icc (-10) 10) := data.region_eq
  have hinner' : riemannianBallOf g x ((1 + 1 / 20) * (9 / Real.sqrt Q)) ⊆ W.domain.carrier := by
    have hbound : (1 + 1 / 20) * 9 ≤ 10 * Real.sqrt (1 - eps) := by
      have h : (189 / 200 : ℝ) ≤ Real.sqrt (1 - eps) := by
        apply Real.le_sqrt_of_sq_le
        linarith [data.neck.eps_small]
      linarith
    have hball := data.neck.ball_subset_image_slab (r := 10) (by norm_num) hsmall
    rw [← hQdef] at hball
    rw [hdom, ← mul_div_assoc]
    exact (riemannianBallOf_mono _ _ (div_le_div_of_nonneg_right hbound hroot.le)).trans hball
  have hinner : riemannianBallOf g x (9 / Real.sqrt Q) ⊆ W.domain.carrier :=
    (riemannianBallOf_mono _ _ (le_mul_of_one_le_left (by positivity) (by norm_num))).trans
      hinner'
  have houter' : W.domain.carrier ⊆
      riemannianBallOf g x ((2 - 1 / 20) * (9 / Real.sqrt Q)) := by
    have hnum : (10 + 6) * Real.sqrt (1 + eps) < (2 - 1 / 20) * 9 := by
      have hs := Real.sq_sqrt (by linarith [data.neck.eps_pos] : 0 ≤ 1 + eps)
      nlinarith [data.neck.eps_small, Real.sqrt_nonneg (1 + eps)]
    rw [hdom]
    intro y hy
    have hcb := data.neck.image_slab_subset_closedBall (r := 10) (by norm_num) hsmall
    rw [← hQdef] at hcb
    have hc := hcb hy
    change riemannianEDistOf g x y ≤ _ at hc
    change riemannianEDistOf g x y < _
    apply hc.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hnum hroot
  have houter : W.domain.carrier ⊆ riemannianBallOf g x (2 * (9 / Real.sqrt Q)) :=
    houter'.trans (riemannianBallOf_mono _ _
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  let W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps (max C1 9) C2 x :=
    { Q_pos := W.Q_pos
      eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      domain := W.domain
      center_inside := W.center_inside
      radius := 9 / Real.sqrt Q
      radius_lower := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hroot.le
      radius_upper := div_le_div_of_nonneg_right (le_max_right _ _) hroot.le
      ball_inside := hinner
      inside_ball := houter
      scalar_bounds := W.scalar_bounds
      rm_bound := W.rm_bound
      alternative := W.alternative
      volume := W.volume
      gradient := W.gradient }
  have halt : W'.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck data := hdata
  refine ⟨W', ?_, ⟨Or.inl ⟨data, halt⟩, ?_, hinner', houter', ?_⟩, rfl⟩
  · intro cap depth heq
    rw [halt] at heq
    cases heq
  · exact div_le_div_of_nonneg_right (by norm_num) hroot.le
  · intro c d heq
    rw [halt] at heq
    cases heq

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.fineMarginGood_of_neck {η η' C1 C2 C1' C2' m : ℝ} (hη : η ≤ η')
    (hη' : η' < 1 / 11) (hC1 : max C1 9 ≤ C1') (hC2 : C2 ≤ C2') (hm : m ≤ 1 / 20)
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η C1 C2 x) (hneck : ∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η' C1' C2' x, W'.capTubeHasNeckChart η' ∧ W'.HasMargins m := by
  obtain ⟨W₁, hW₁, hM₁, -⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_of_neck (alpha := η) W hneck
  have hM₃ := (LongTime.hasMargins_mono (LongTime.hasMargins_monoEps hM₁ hη hη') hm).enlarge_constants
    hC1 hC2
  exact ⟨(W₁.monoEps hη hη').enlargeConstants hC1 hC2,
    (hW₁.mono_eps hη hη' hη hη').enlarge_constants hC1 hC2, hM₃⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_or_cap_or_wholeComponent {η η' C1 C2 C1' C2' m : ℝ} (hη : η ≤ η')
    (hη' : η' < 1 / 11) (hC1 : max C1 9 ≤ C1') (hC2 : C2 ≤ C2') (hm : m ≤ 1 / 20)
    (hgood : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η C1 C2 x, W.capTubeHasNeckChart η) :
    (∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η' C1' C2' x, W'.capTubeHasNeckChart η' ∧ W'.HasMargins m) ∨
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η C1 C2 x, W.capTubeHasNeckChart η ∧
        ((∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) ∨ W.domain.carrier = connectedComponent x) := by
  obtain ⟨W, hW⟩ := hgood
  cases hA : W.alternative with
  | neck data => exact Or.inl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.fineMarginGood_of_neck hη hη' hC1 hC2 hm W ⟨data, hA⟩)
  | cap data deep => exact Or.inr ⟨W, hW, Or.inl ⟨data, deep, hA⟩⟩
  | positive whole data sec => exact Or.inr ⟨W, hW, Or.inr whole⟩
  | round whole data => exact Or.inr ⟨W, hW, Or.inr whole⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.neck_free_of_not_fineMarginGood {η η' C1 C2 C1' C2' m : ℝ} (hη : η ≤ η')
    (hη' : η' < 1 / 11) (hC1 : max C1 9 ≤ C1') (hC2 : C2 ≤ C2') (hm : m ≤ 1 / 20)
    (hbad : ¬ ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η' C1' C2' x,
      W'.capTubeHasNeckChart η' ∧ W'.HasMargins m)
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η C1 C2 x) : ¬ ∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n :=
  fun hneck => hbad (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.fineMarginGood_of_neck hη hη' hC1 hC2 hm W hneck)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.cap_or_whole_of_not_neck {η C1 C2 : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η C1 C2 x)
    (h : ¬ ∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) :
    (∃ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) ∨ W.domain.carrier = connectedComponent x := by
  cases hA : W.alternative with
  | neck data => exact absurd ⟨data, hA⟩ h
  | cap data deep => exact Or.inl ⟨data, deep, rfl⟩
  | positive whole data sec => exact Or.inr whole
  | round whole data => exact Or.inr whole

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier} {ηfine ηout C1' C2 m : ℝ} {k : ℕ}

theorem frequently_neck_free (D : E.BufferedFootprintData p q ηout C1' C2 m k)
    (hle : ηfine ≤ neckModelTolerance (ηout / 2)) {η C1 : ℝ} (hη : η ≤ ηfine)
    (hC1 : max C1 9 ≤ C1') (hm : m ≤ 1 / 20) {C1out C2out : ℝ} (h1 : 2 * C1' ≤ C1out)
    (h2 : 1000 * C2 ≤ C2out)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout) :
    ∃ᶠ n in atTop, ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n)) η C1 C2 p,
      ¬ ∃ nn, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nn := by
  have hfine : ηfine < 1 / 11 := by
    have := (hle.trans (neckModelTolerance_le _))
    linarith [D.ηout_lt]
  exact (frequently_not_fineMargin D hle h1 h2 hnot).mono fun n hn W =>
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.neck_free_of_not_fineMarginGood hη hfine hC1 le_rfl hm hn W



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
