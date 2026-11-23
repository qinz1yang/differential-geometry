module

public import DifferentialGeometry.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.BigonChartTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingCylinderSquare
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LoopTheoremDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBoundaryCollars
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ShellCrossingFan

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_boundary_arc_chart_of_exterior_collar
    {D W G : Set (ℝ × ℝ)} {q : (Fin 3 → ℝ) → ℝ × ℝ}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {γ : ℝ → ℝ × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc (-d) d) G)
    (hG : G ⊆ q '' stdSimplexBoundary 2) {ρ : (ℝ × ℝ) × ℝ → ℝ × ℝ}
    (hρ : IsPLHomeomorphOn ρ ((q '' stdSimplexBoundary 2) ×ˢ Icc 0 c) W)
    (hzero : ∀ x ∈ q '' stdSimplexBoundary 2, ρ (x, 0) = x)
    (hWD : W ∩ D = q '' stdSimplexBoundary 2) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      e.source = Ioo (-d) d ×ˢ Ioo (-1 : ℝ) c ∧
      IsPLHomeomorphOn e e.source e.target ∧
      (∀ t ∈ Ioo (-d) d, ∀ r ∈ Ico (0 : ℝ) c, e (t, r) = ρ (γ t, r)) ∧
      (∀ t ∈ Ioo (-d) d, e (t, 0) = γ t) ∧
      ∀ t ∈ Ioo (-d) d, ∀ r ∈ Ioo (-1 : ℝ) 0,
        e (t, r) ∈ D \ (q '' stdSimplexBoundary 2) := by
  let B := q '' stdSimplexBoundary 2
  have hB : IsPolyhedron B :=
    isPolyhedron_stdSimplexBoundary_two.image_of_isPiecewiseAffineOn
      (hq.restrict isPolyhedron_stdSimplexBoundary_two
        (fun _ hx => hx.1)).isPiecewiseAffineOn
      (hq.bijOn.injOn.mono (fun _ hx => hx.1))
  obtain ⟨A, K, σ, -, -, -, hcover, hσ, hσone, -, -, hσinside⟩ :=
    hq.exists_disk_boundary_collar (U := univ) (by simp)
  have hAD : A ⊆ D := hcover ▸ subset_union_right
  have hBA : B ⊆ A := fun x hx => hσone x hx ▸ hσ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hAW : A ∩ W = B := Subset.antisymm
    (fun _ hx => hWD.subset ⟨hx.2, hAD hx.1⟩)
    (fun x hx => ⟨hBA hx, hzero x hx ▸ hρ.bijOn.mapsTo ⟨hx, le_rfl, hc.le⟩⟩)
  have hshift : IsPLHomeomorphOn (fun r : ℝ => r + 1) (Icc (-1) 0) (Icc 0 1) := by
    simpa only [one_mul, zero_add] using isPLHomeomorphOn_mul_add_Icc
      (by norm_num : (0 : ℝ) < 1) (a := -1) (b := 0) (a' := 0) (b' := 1)
      (by norm_num : (1 : ℝ) * (-1) + 1 = 0) (by norm_num : (1 : ℝ) * 0 + 1 = 1)
  let σ' := σ ∘ Prod.map id (fun r : ℝ => r + 1)
  have hσ' : IsPLHomeomorphOn σ' (B ×ˢ Icc (-1 : ℝ) 0) A :=
    (hB.isPLHomeomorphOn_id.prodMap hshift).trans hσ
  have hσ'zero (x) (hx : x ∈ B) : σ' (x, 0) = x := by
    simpa [σ'] using hσone x hx
  have hagree : EqOn σ' ρ ((B ×ˢ Icc (-1 : ℝ) 0) ∩ (B ×ˢ Icc 0 c)) := by
    rintro ⟨x, r⟩ hr
    have hr0 : r = 0 := le_antisymm hr.1.2.2 hr.2.2.1
    subst r
    exact (hσ'zero x hr.1.1).trans (hzero x hr.1.1).symm
  have hsurj : SurjOn σ' ((B ×ˢ Icc (-1 : ℝ) 0) ∩ (B ×ˢ Icc 0 c)) (A ∩ W) := by
    intro x hx
    have hxB := hAW.subset hx
    exact ⟨(x, 0), ⟨⟨hxB, by norm_num⟩, hxB, le_rfl, hc.le⟩, hσ'zero x hxB⟩
  obtain ⟨ψ, hψ, hleft, hright⟩ := exists_isPLHomeomorphOn_union
    (hB.prod isHPolytope_Icc.isPolyhedron) (hB.prod isHPolytope_Icc.isPolyhedron)
    hσ' hρ hagree hsurj
  have hunion : (B ×ˢ Icc (-1 : ℝ) 0) ∪ (B ×ˢ Icc 0 c) = B ×ˢ Icc (-1 : ℝ) c := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.trans hc.le⟩
      · exact ⟨hz.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hz.2.1, hz.2.2⟩
    · rintro ⟨hzB, ha, hb⟩
      by_cases hr : z.2 ≤ 0
      · exact Or.inl ⟨hzB, ha, hr⟩
      · exact Or.inr ⟨hzB, (lt_of_not_ge hr).le, hb⟩
  rw [hunion] at hψ
  let T := Icc (-d) d ×ˢ Icc (-1 : ℝ) c
  have hdom : G ×ˢ Icc (-1 : ℝ) c ⊆ B ×ˢ Icc (-1 : ℝ) c := prod_mono_left hG
  have hGpoly : IsPolyhedron G := by
    rw [← hγ.image_eq]
    exact (isPLBall_Icc (by linarith : -d < d)).isPolyhedron.image_of_isPiecewiseAffineOn
      hγ.isPiecewiseAffineOn hγ.bijOn.injOn
  have hφ := (hγ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans
    (hψ.restrict (hGpoly.prod isHPolytope_Icc.isPolyhedron) hdom)
  let U := Ioo (-d) d ×ˢ Ioo (-1 : ℝ) c
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUT : U ⊆ T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  obtain ⟨e, heU, heφ⟩ :=
    DifferentialGeometry.Topology.exists_openPartialHomeomorph_of_continuousOn_injOn_finrank
      rfl hU (hφ.isPiecewiseAffineOn.continuousOn.mono hUT) (hφ.bijOn.injOn.mono hUT)
  have hepl : IsPiecewiseAffineOn e e.source := by
    rw [heU]
    exact (hφ.isPiecewiseAffineOn.mono hU hUT).congr (fun x _ => heφ x)
  refine ⟨e, heU, isPLHomeomorphOn_openPartialHomeomorph e hepl, ?_, ?_, ?_⟩
  · intro t ht r hr
    rw [heφ]
    exact hright ⟨hG (hγ.bijOn.mapsTo (Ioo_subset_Icc_self ht)), hr.1, hr.2.le⟩
  · intro t ht
    rw [heφ]
    exact (hright ⟨hG (hγ.bijOn.mapsTo (Ioo_subset_Icc_self ht)), le_rfl, hc.le⟩).trans
      (hzero _ (hG (hγ.bijOn.mapsTo (Ioo_subset_Icc_self ht))))
  · intro t ht r hr
    rw [heφ]
    change ψ (γ t, r) ∈ D \ (q '' stdSimplexBoundary 2)
    rw [hleft ⟨hG (hγ.bijOn.mapsTo (Ioo_subset_Icc_self ht)), hr.1.le, hr.2.le⟩]
    change σ (γ t, r + 1) ∈ D \ (q '' stdSimplexBoundary 2)
    exact hσinside ⟨hG (hγ.bijOn.mapsTo (Ioo_subset_Icc_self ht)),
      by linarith [hr.1], by linarith [hr.2]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_axis_charts_of_exterior_collar_paths
    {D W A B : Set (ℝ × ℝ)} {q : (Fin 3 → ℝ) → ℝ × ℝ}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ 2 * d)
    {γ : Fin 2 → ℝ → ℝ × ℝ}
    (hγ : ∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d))
    (hγbd : ∀ k, γ k '' Icc (-d) d ⊆ q '' stdSimplexBoundary 2)
    (hdis : Pairwise fun i j => Disjoint (γ i '' Icc (-d) d) (γ j '' Icc (-d) d))
    (hB : B ⊆ q '' stdSimplexBoundary 2)
    (hAB : A ∩ B = {γ 0 0, γ 1 0})
    (hpos : ∀ k, γ k '' Icc 0 d ⊆ A) (hneg : ∀ k, γ k '' Icc (-d) 0 ⊆ B)
    {ρ : (ℝ × ℝ) × ℝ → ℝ × ℝ}
    (hρ : IsPLHomeomorphOn ρ ((q '' stdSimplexBoundary 2) ×ˢ Icc 0 c) W)
    (hzero : ∀ x ∈ q '' stdSimplexBoundary 2, ρ (x, 0) = x)
    (hWD : W ∩ D = q '' stdSimplexBoundary 2) :
    let X := A ∪ ⋃ k, (fun r : ℝ => ρ (γ k (-r / 2), r)) '' Icc 0 c
    let Y := B ∪ ⋃ k, (fun r : ℝ => ρ (γ k (r / 2), r)) '' Icc 0 c
    ∀ k, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (ε : ℝ),
      0 < ε ∧ IsPLHomeomorphOn e e.source e.target ∧ e (0, 0) = γ k 0 ∧
      Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ Y ↔ p.2 = 0) ∧
      ∀ s ∈ Ioo (-ε) ε, e (0, s) ∈ X := by
  dsimp only
  have hd : 0 < d := by linarith
  have h0d : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have hhalf {r : ℝ} (hr : r ∈ Icc 0 c) : r / 2 ∈ Icc (-d) d := by
    constructor <;> linarith [hr.1, hr.2]
  have hjoint {i j : Fin 2} {s t : ℝ} (hs : s ∈ Icc (-d) d)
      (ht : t ∈ Icc (-d) d) (heq : γ i s = γ j t) : i = j ∧ s = t := by
    by_cases hij : i = j
    · subst j
      exact ⟨rfl, (hγ i).bijOn.injOn hs ht heq⟩
    · exact False.elim (disjoint_left.mp (hdis hij) (mem_image_of_mem _ hs)
        ⟨t, ht, heq.symm⟩)
  have hγB (k : Fin 2) {t : ℝ} (ht : t ∈ Icc (-d) d) : γ k t ∈ B ↔ t ≤ 0 := by
    constructor
    · intro hb
      by_contra hn
      have ha := hpos k (mem_image_of_mem _ (show t ∈ Icc 0 d from
        ⟨(lt_of_not_ge hn).le, ht.2⟩))
      rcases hAB.subset ⟨ha, hb⟩ with h | h
      · have heq := (hjoint ht h0d h).2
        exact hn heq.le
      · have heq := (hjoint ht h0d h).2
        exact hn heq.le
    · intro ht0
      exact hneg k (mem_image_of_mem _ ⟨ht.1, ht0⟩)
  let Y := B ∪ ⋃ k, (fun r : ℝ => ρ (γ k (r / 2), r)) '' Icc 0 c
  have hYD : Y ∩ D ⊆ q '' stdSimplexBoundary 2 := by
    rintro y ⟨hy | hy, hyD⟩
    · exact hB hy
    · obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.mp hy
      exact hWD.subset ⟨hρ.bijOn.mapsTo
        ⟨hγbd k (mem_image_of_mem _ (hhalf hr)), hr⟩, hyD⟩
  intro k
  obtain ⟨e, hesrc, hepl, heout, hezero, hein⟩ :=
    hq.exists_boundary_arc_chart_of_exterior_collar hc hd (hγ k) (hγbd k) hρ hzero hWD
  have hpre {t r : ℝ} (ht : t ∈ Ioo (-d) d) (hr : r ∈ Ioo (-1 : ℝ) c) :
      e (t, r) ∈ Y ↔ r = 2 * max t 0 := by
    have htI := Ioo_subset_Icc_self ht
    by_cases hr0 : 0 ≤ r
    · rw [heout t ht r ⟨hr0, hr.2⟩]
      constructor
      · rintro (hy | hy)
        · have heq := hρ.bijOn.injOn
            ⟨hγbd k (mem_image_of_mem _ htI), hr0, hr.2.le⟩
            ⟨hB hy, le_rfl, hc.le⟩ (hzero _ (hB hy)).symm
          have hrz : r = 0 := congrArg Prod.snd heq
          have hbase : γ k t = ρ (γ k t, r) := congrArg Prod.fst heq
          have ht0 := (hγB k htI).mp (by rw [hbase]; exact hy)
          rw [hrz, max_eq_right ht0, mul_zero]
        · obtain ⟨j, s, hs, hse⟩ := mem_iUnion.mp hy
          have heq := hρ.bijOn.injOn
            ⟨hγbd j (mem_image_of_mem _ (hhalf hs)), hs⟩
            ⟨hγbd k (mem_image_of_mem _ htI), hr0, hr.2.le⟩ hse
          have hsr : s = r := congrArg Prod.snd heq
          have hst : s / 2 = t := (hjoint (hhalf hs) htI (congrArg Prod.fst heq)).2
          rw [max_eq_left (by linarith [hs.1] : 0 ≤ t)]
          linarith
      · intro heq
        by_cases ht0 : t ≤ 0
        · have hrz : r = 0 := by simpa only [max_eq_right ht0, mul_zero] using heq
          rw [hrz, hzero _ (hγbd k (mem_image_of_mem _ htI))]
          exact Or.inl ((hγB k htI).mpr ht0)
        · have hrt : r / 2 = t := by rw [max_eq_left (lt_of_not_ge ht0).le] at heq; linarith
          exact Or.inr (mem_iUnion.mpr ⟨k, r, ⟨hr0, hr.2.le⟩,
            by change ρ (γ k (r / 2), r) = _; rw [hrt]⟩)
    · have hrneg : r < 0 := lt_of_not_ge hr0
      have hnot : e (t, r) ∉ Y := fun hy =>
        (hein t ht r ⟨hr.1, hrneg⟩).2 (hYD ⟨hy, (hein t ht r ⟨hr.1, hrneg⟩).1⟩)
      refine ⟨fun hy => (hnot hy).elim, ?_⟩
      intro heq
      exfalso
      linarith [le_max_right t 0]
  let F := shellCrossingFan
  let e' := F.toOpenPartialHomeomorph.trans e
  have hFzero : F (0, 0) = (0, 0) := by norm_num [F, shellCrossingFan]
  have h0source : (0, 0) ∈ e'.source := by
    change (0, 0) ∈ univ ∩ F ⁻¹' e.source
    exact ⟨mem_univ _, by rw [mem_preimage, hFzero, hesrc]; exact ⟨by constructor <;> linarith,
      by constructor <;> linarith⟩⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (e'.open_source.mem_nhds h0source)
  have hbox : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e'.source := by
    intro p hp
    apply hεsub
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero,
      max_lt_iff, abs_lt, Prod.fst_zero, Prod.snd_zero, mem_prod, mem_Ioo] using hp
  have hsource {p : ℝ × ℝ} (hp : p ∈ e'.source) :
      F p ∈ Ioo (-d) d ×ˢ Ioo (-1 : ℝ) c := hesrc ▸ hp.2
  have he'pl : IsPiecewiseAffineOn e' e'.source := by
    exact hepl.isPiecewiseAffineOn.comp
      isPLHomeomorphOn_shellCrossingFan.isPiecewiseAffineOn
  refine ⟨e', ε, hε, isPLHomeomorphOn_openPartialHomeomorph e' he'pl, ?_, hbox, ?_, ?_⟩
  · change e (F (0, 0)) = γ k 0
    rw [hFzero, hezero 0 (by constructor <;> linarith)]
  · intro p hp
    change e (F p) ∈ Y ↔ p.2 = 0
    exact (hpre (hsource (hbox hp)).1 (hsource (hbox hp)).2).trans
      (shellCrossingFan_horizontal_iff p)
  · intro s hs
    have hp := hsource (hbox (show (0, s) ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε from
      ⟨⟨neg_neg_of_pos hε, hε⟩, hs⟩))
    change e (F (0, s)) ∈ A ∪ _
    by_cases hs0 : 0 ≤ s
    · have hform : F (0, s) = (-s / 2, s) := by
        dsimp [F, shellCrossingFan]
        rw [max_eq_right (by linarith : (0 : ℝ) - s / 2 ≤ 0)]
        ext <;> dsimp <;> ring
      rw [hform] at hp ⊢
      rw [heout (-s / 2) hp.1 s ⟨hs0, hp.2.2⟩]
      exact Or.inr (mem_iUnion.mpr ⟨k, s, ⟨hs0, hp.2.2.le⟩, rfl⟩)
    · have hform : F (0, s) = (-s / 2, 0) := by
        dsimp [F, shellCrossingFan]
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ 0 - s / 2)]
        ext <;> dsimp <;> ring
      rw [hform] at hp ⊢
      rw [hezero (-s / 2) hp.1]
      exact Or.inl (hpos k (mem_image_of_mem _ ⟨by linarith, hp.1.2.le⟩))

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_axis_charts_of_expanded_square_paths
    {A B : Set (ℝ × ℝ)} {γ : Fin 2 → ℝ → ℝ × ℝ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ 2 * d)
    (hγ : ∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d))
    (hγbd : ∀ k, γ k '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint (γ 0 '' Icc (-d) d) (γ 1 '' Icc (-d) d))
    (hB : B ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hAB : A ∩ B = {γ 0 0, γ 1 0})
    (hpos : ∀ k, γ k '' Icc 0 d ⊆ A) (hneg : ∀ k, γ k '' Icc (-d) 0 ⊆ B) :
    let ηX := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (-r / 2), r)
    let ηY := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (r / 2), r)
    let X := A ∪ (ηX 0 '' Icc 0 c ∪ ηX 1 '' Icc 0 c)
    let Y := B ∪ (ηY 0 '' Icc 0 c ∪ ηY 1 '' Icc 0 c)
    ∀ k, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (ε : ℝ),
      0 < ε ∧ IsPLHomeomorphOn e e.source e.target ∧ e (0, 0) = γ k 0 ∧
      Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ Y ↔ p.2 = 0) ∧
      ∀ s ∈ Ioo (-ε) ε, e (0, s) ∈ X := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let ρ := squareShellFlatten c
  let W := ρ '' (frontier P ×ˢ Icc 0 c)
  have hP : IsPLBall 2 P := isPLBall_unit_square
  obtain ⟨q, hq⟩ := hP
  have hfront : q '' stdSimplexBoundary 2 = frontier P :=
    hq.image_stdSimplexBoundary_eq_frontier_real_prod
  have hBD : frontier P ⊆ P := (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hf := isPLHomeomorphOn_squareShellFlatten hc
  have hBDpoly : IsPolyhedron (frontier P) := by
    rw [← hfront]
    exact hq.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hρ : IsPLHomeomorphOn ρ (frontier P ×ˢ Icc 0 c) W :=
    hf.restrict (hBDpoly.prod isHPolytope_Icc.isPolyhedron) subset_union_right
  have hzero (x) (hx : x ∈ frontier P) : ρ (x, 0) = x :=
    square_shell_flatten_zero hc.le (hBD hx)
  have hWD : W ∩ P = frontier P := by
    apply Subset.antisymm
    · rintro x ⟨⟨⟨p, r⟩, ⟨hp, hr⟩, heq⟩, hx⟩
      have hx0 : (x, (0 : ℝ)) ∈ P ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
      have heq' := hf.bijOn.injOn (Or.inr ⟨hp, hr⟩) (Or.inl hx0)
        (heq.trans (square_shell_flatten_zero hc.le hx).symm)
      have hpx : p = x := congrArg Prod.fst heq'
      exact hpx ▸ hp
    · intro x hx
      exact ⟨⟨(x, 0), ⟨hx, le_rfl, hc.le⟩, hzero x hx⟩, hBD hx⟩
  have hpair : Pairwise fun i j => Disjoint (γ i '' Icc (-d) d) (γ j '' Icc (-d) d) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have h := exists_axis_charts_of_exterior_collar_paths hq hc hcd hγ
    (fun k => hfront.symm ▸ hγbd k) hpair (hfront.symm ▸ hB) hAB hpos hneg
    (hfront.symm ▸ hρ) (fun x hx => hzero x (hfront ▸ hx)) (hWD.trans hfront.symm)
  have hunion (T : Fin 2 → Set (ℝ × ℝ)) : (⋃ k, T k) = T 0 ∪ T 1 := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  simpa only [hunion, ρ] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_swapped_axis_charts_of_expanded_square_paths
    {A B : Set (ℝ × ℝ)} {γ : Fin 2 → ℝ → ℝ × ℝ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ 2 * d)
    (hγ : ∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d))
    (hγbd : ∀ k, γ k '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hdis : Disjoint (γ 0 '' Icc (-d) d) (γ 1 '' Icc (-d) d))
    (hA : A ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hAB : A ∩ B = {γ 0 0, γ 1 0})
    (hpos : ∀ k, γ k '' Icc 0 d ⊆ A) (hneg : ∀ k, γ k '' Icc (-d) 0 ⊆ B) :
    let ηX := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (-r / 2), r)
    let ηY := fun (k : Fin 2) (r : ℝ) => squareShellFlatten c (γ k (r / 2), r)
    let X := A ∪ (ηX 0 '' Icc 0 c ∪ ηX 1 '' Icc 0 c)
    let Y := B ∪ (ηY 0 '' Icc 0 c ∪ ηY 1 '' Icc 0 c)
    ∀ k, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (ε : ℝ),
      0 < ε ∧ IsPLHomeomorphOn e e.source e.target ∧ e (0, 0) = γ k 0 ∧
      Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ X ↔ p.2 = 0) ∧
      ∀ s ∈ Ioo (-ε) ε, e (0, s) ∈ Y := by
  let γ' := fun (k : Fin 2) (t : ℝ) => γ k (-t)
  have hn : IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (-d) d) (Icc (-d) d) := by
    simpa only [neg_one_mul, add_zero] using
      isPLHomeomorphOn_mul_add_Icc_of_neg (m := (-1 : ℝ)) (c := 0)
        (a := -d) (b := d) (a' := -d) (b' := d)
        (by norm_num) (by ring) (by ring)
  have himage (k) : γ' k '' Icc (-d) d = γ k '' Icc (-d) d := by
    change (γ k ∘ fun t => -t) '' Icc (-d) d = _
    rw [image_comp, hn.image_eq]
  have hγ' (k) : IsPLHomeomorphOn (γ' k) (Icc (-d) d) (γ' k '' Icc (-d) d) := by
    rw [himage]
    exact hn.trans (hγ k)
  have hpos' (k) : γ' k '' Icc 0 d ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    exact hneg k ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  have hneg' (k) : γ' k '' Icc (-d) 0 ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact hpos k ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  have h := exists_axis_charts_of_expanded_square_paths hc hcd hγ'
    (fun k => (himage k).symm ▸ hγbd k)
    (by simpa only [himage] using hdis) hA
    (by simpa only [γ', neg_zero, inter_comm] using hAB) hpos' hneg'
  simpa only [γ', neg_zero, neg_div, neg_neg] using h

end DifferentialGeometry.Topology.PiecewiseLinear
