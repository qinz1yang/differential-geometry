module

public import DifferentialGeometry.Topology.Connected.RelativeBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback
public import DifferentialGeometry.Topology.Collar.Bicollar.BicollarLocalSide
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnClosure
public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcSplit
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LoopTheoremDiskTopology

public section

section PLCellBoundaryDiskSeparation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

theorem IsPLCellOn.inter_closure_boundary_sdiff_eq_boundary
    {V S D J : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S) :
    D ∩ closure (S \ D) = J := by
  obtain ⟨P, p, u, hp, hu, hVP, hSP⟩ := hV
  have hP : IsPLBall 3 P := ⟨p, hp⟩
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hp] at hSP
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hDP : D ⊆ u '' P := by
    rw [← hVP]
    exact hDS.trans (by rw [hSP, hVP]; exact image_mono hfrP)
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hright : ∀ y ∈ u '' P, u (g y) = y :=
    fun y hy => hu.injOn.bijOn_image.invOn_invFunOn.2 hy
  have hDimage : u '' (g '' D) = D := by
    rw [image_image]
    calc
      (u ∘ g) '' D = id '' D := image_congr fun y hy => hright y (hDP hy)
      _ = D := image_id _
  have hJimage : u '' (g '' J) = J := by
    rw [image_image]
    calc
      (u ∘ g) '' J = id '' J :=
        image_congr fun y hy => hright y (hDP (hD.boundary_subset hy))
      _ = J := image_id _
  have hDfr : g '' D ⊆ frontier P := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hSP.subset (hDS hy)
    rw [← hzy, hleft (hfrP hz)]
    exact hz
  have hsource := hP.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
    hq hDfr
  have hclosure : closure (frontier P \ g '' D) ⊆ frontier P :=
    closure_minimal sdiff_subset isClosed_frontier
  have hclosed : IsClosed (u '' closure (frontier P \ g '' D)) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure
      (hclosure.trans hfrP)).image_of_continuousOn
        (hu.continuousOn.mono (hclosure.trans hfrP))).isClosed
  have hcl : closure (u '' (frontier P \ g '' D)) =
      u '' closure (frontier P \ g '' D) :=
    subset_antisymm (closure_minimal (image_mono subset_closure) hclosed)
      (ContinuousOn.image_closure (hu.continuousOn.mono (hclosure.trans hfrP)))
  have hdiff : u '' (frontier P \ g '' D) = S \ D := by
    rw [(hu.injOn.mono hfrP).image_sdiff_subset hDfr, ← hSP, hDimage]
  have hinter : u '' ((g '' D) ∩ closure (frontier P \ g '' D)) =
      (u '' (g '' D)) ∩ (u '' closure (frontier P \ g '' D)) :=
    image_inter_on fun x hx y hy hxy => hu.injOn (hclosure.trans hfrP hx)
      (hDfr.trans hfrP hy) hxy
  calc
    D ∩ closure (S \ D) = (u '' (g '' D)) ∩
        (u '' closure (frontier P \ g '' D)) := by rw [hDimage, ← hcl, hdiff]
    _ = u '' ((g '' D) ∩ closure (frontier P \ g '' D)) := hinter.symm
    _ = J := by rw [hsource, ← hqJ, hJimage]

theorem IsPLCellOn.inter_closure_sdiff_of_eventually_eq
    {V S T D J : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) :
    D ∩ closure (T \ D) = J := by
  have hcl : ∀ x ∈ D, x ∈ closure (T \ D) ↔ x ∈ closure (S \ D) := by
    intro x hx
    obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp (hlocal x hx)
    constructor
    · intro hxcl
      have hsub : O ∩ (T \ D) ⊆ S \ D := fun y hy => ⟨(hOO hy.1).mp hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
    · intro hxcl
      have hsub : O ∩ (S \ D) ⊆ T \ D := fun y hy => ⟨(hOO hy.1).mpr hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
  have heq : D ∩ closure (T \ D) = D ∩ closure (S \ D) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (hcl x hx.1).mp hx.2⟩,
      fun hx => ⟨hx.1, (hcl x hx.1).mpr hx.2⟩⟩
  exact heq.trans (hV.inter_closure_boundary_sdiff_eq_boundary hD hDS)

theorem IsPLCellOn.subset_or_disjoint_disk_of_eventually_eq
    {V S T D J Y : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S)
    (hY : IsPreconnected Y) (hYT : Y ⊆ T) (hYJ : Disjoint Y J) :
    Y ⊆ D ∨ Disjoint D Y :=
  DifferentialGeometry.Topology.IsPreconnected.subset_or_disjoint_of_disjoint_relativeBoundary
    hY hYT hD.isCompact.isClosed
    ((hV.inter_closure_sdiff_of_eventually_eq hD hDS hlocal).symm ▸ hYJ)

end DifferentialGeometry.Topology.PiecewiseLinear
end PLCellBoundaryDiskSeparation

section PLCellChartLocalSide

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  {c : OpenPartialHomeomorph M E3}

theorem IsPLCellOn.isBicollared_frontier_in_chart {V VB : Set M} (hV : IsPLCellOn 3 V VB)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hVc : V ⊆ c.source) :
    IsBicollared (frontier V) := by
  obtain ⟨hVi, hVfr⟩ := hV.isPLBall_image_chart hc hVc
  have hS : IsPLSphere 2 (frontier (c '' V)) := hVi.isPLSphere_frontier
  have hpoly : IsPolyhedralManifold (n := 3) 2 (frontier (c '' V)) := by
    have h := isPolyhedralSphere_chart_symm_image (chartAt E3 (0 : E3))
      (chart_mem_atlas _ _) hS (by rw [chartAt_self_eq]; exact subset_univ _)
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, image_id] using h.isPolyhedralManifold
  have hSt : frontier (c '' V) ⊆ c.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hVi.isPolyhedron.isClosed.frontier_subset hz
    exact c.map_source (hVc hx)
  have hnhds : c.target ∈ 𝓝ˢ (frontier (c '' V)) :=
    subset_interior_iff_mem_nhdsSet.mp (c.open_target.interior_eq.symm ▸ hSt)
  have hi : IsOpenEmbedding (fun x : c.target => c.symm x) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap c.continuousOn_symm.domRestrict
      (fun x y hxy => Subtype.ext (c.symm.injOn x.2 y.2 hxy))
    intro U hU
    change IsOpen ((c.symm ∘ Subtype.val) '' U)
    rw [image_comp]
    apply c.isOpen_image_symm_of_subset_target (c.open_target.isOpenMap_subtype_val U hU)
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hbi := hpoly.isBicollared_image (hpoly.isTwoSided hS.isConnected) hnhds hi
  have heq : c.symm '' frontier (c '' V) = frontier V := by
    rw [← hVfr, hV.boundary_eq_frontier]
    exact c.symm_image_image_of_subset_source (hV.isCompact.isClosed.frontier_subset.trans hVc)
  rwa [heq] at hbi

theorem IsPLCellOn.exists_mem_nhds_of_inter_frontier_subset_in_chart {V VB R RB O : Set M}
    (hV : IsPLCellOn 3 V VB) (hR : IsPLCellOn 3 R RB)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hVc : V ⊆ c.source)
    (hO : IsOpen O) (hRO : O ∩ frontier R ⊆ V)
    (hint : Disjoint (interior R) (interior V)) {y : M} (hyO : y ∈ O)
    (hyR : y ∈ R) (hyV : y ∈ frontier V) :
    ∃ U ∈ 𝓝 y, U ∩ frontier V ⊆ R ∧ U \ V ⊆ interior R := by
  have hbi := hV.isBicollared_frontier_in_chart hc hVc
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  let _ : LocallyConnectedSpace (frontier V) := hbi.locallyConnectedSpace
  have hVreg : V ⊆ closure (interior V) := by
    rw [← hV.sdiff_boundary_eq_interior, hV.closure_sdiff_boundary]
  have hyRc : y ∈ closure (interior R) := by
    rw [← hR.sdiff_boundary_eq_interior, hR.closure_sdiff_boundary]
    exact hyR
  exact hbi.exists_mem_nhds_of_inter_frontier_subset hV.isCompact.isClosed hR.isCompact.isClosed
    hVreg hO hRO hint hyO hyRc hyV

end DifferentialGeometry.Topology.PiecewiseLinear
end PLCellChartLocalSide

section PLCellOnPolyhedralBall

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isPolyhedralBall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {d : ℕ} {C B : Set M} (hC : IsPLCellOn d C B) : IsPolyhedralBall (n := 3) d C := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hC
  have hP : IsPLBall d P := ⟨r, hr⟩
  obtain ⟨T, -, hTP⟩ := hu.exists_pLPiece_of_isPolyhedron hP.isPolyhedron
  exact ⟨⟨3, T⟩, hTP.symm ▸ hP⟩

theorem IsPolyhedralBall.exists_isPLCellOn {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {d : ℕ} {C : Set M} (hC : IsPolyhedralBall (n := 3) d C) (hd : d ≤ 3) :
    ∃ B : Set M, IsPLCellOn d C B := by
  obtain ⟨-, -, ⟨P, r, -, hr, -, -, -⟩, -⟩ := exists_isPLCellOn_of_le_three d hd
  obtain ⟨T, q, hq⟩ := hC
  have hP : IsPLBall d P := ⟨r, hr⟩
  have hf := hr.symm.trans hq
  have hpl := T.piece.isPLOn_comp hf.isPiecewiseAffineOn hf.bijOn.mapsTo
  have hinj := T.piece.bijOn.injOn.comp hf.bijOn.injOn hf.bijOn.mapsTo
  have hu := hpl.isPLHomeomorphInto hP.isPolyhedron.isCompact hinj
  refine ⟨(T.piece.map ∘ (q ∘ Function.invFunOn r _)) '' (r '' stdSimplexBoundary d),
    P, r, T.piece.map ∘ (q ∘ Function.invFunOn r _), hr, hu, ?_, rfl⟩
  rw [image_comp, hf.image_eq, T.piece.bijOn.image_eq]

theorem IsPolyhedralBall.isPLCellOn {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C : Set M} (hC : IsPolyhedralBall (n := 3) 3 C) :
    IsPLCellOn 3 C (frontier C) := by
  obtain ⟨B, hB⟩ := hC.exists_isPLCellOn le_rfl
  exact hB.boundary_eq_frontier ▸ hB

end DifferentialGeometry.Topology.PiecewiseLinear
end PLCellOnPolyhedralBall

section PLCellOnStability

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

theorem exists_dist_lt_image_interior_stable_of_isPLCellOn {S B Kc : Set M₁} {F : M₁ → M₂}
    (hS : IsPLCellOn 3 S B) (hFc : ContinuousOn F S) (hFi : InjOn F S) (hK : IsCompact Kc)
    (hKS : Kc ⊆ S \ B) :
    ∃ δ > 0, ∀ G : M₁ → M₂, IsPLHomeomorphInto 3 G S → (∀ z ∈ S, dist (F z) (G z) < δ) →
      F '' Kc ⊆ interior (G '' S) := by
  classical
  have hloc : LocallyConnectedSpace M₂ :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M₂
  have hKsub : Kc ⊆ S := fun x hx => (hKS hx).1
  have hWopen : IsOpen (F '' (S \ B)) := by
    rw [hS.sdiff_boundary_eq_interior]
    exact isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) isOpen_interior
      (hFc.mono interior_subset) (hFi.mono interior_subset)
  have hsep : ∀ z ∈ B, F z ∉ F '' (S \ B) := by
    rintro z hz ⟨y, hy, hyz⟩
    have hyz' : y = z := hFi hy.1 (hS.boundary_subset hz) hyz
    subst hyz'
    exact hy.2 hz
  have key : ∀ x : M₁, ∃ (V : Set M₂) (d : ℝ), x ∈ Kc →
      IsOpen V ∧ IsPreconnected V ∧ Metric.ball (F x) d ⊆ V ∧ 0 < d ∧
        ∀ v ∈ V, ∀ z ∈ B, d ≤ dist v (F z) := by
    intro x
    by_cases hx : x ∈ Kc
    · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hWopen (F x) ⟨x, hKS hx, rfl⟩
      have hVopen : IsOpen (connectedComponentIn (Metric.ball (F x) (r / 4)) (F x)) :=
        Metric.isOpen_ball.connectedComponentIn
      have hmem : F x ∈ connectedComponentIn (Metric.ball (F x) (r / 4)) (F x) :=
        mem_connectedComponentIn (Metric.mem_ball_self (by linarith))
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hVopen (F x) hmem
      refine ⟨connectedComponentIn (Metric.ball (F x) (r / 4)) (F x), min ρ (r / 4), fun _ =>
        ⟨hVopen, isPreconnected_connectedComponentIn,
          (Metric.ball_subset_ball (min_le_left _ _)).trans hρsub, lt_min hρ (by linarith), ?_⟩⟩
      intro v hv z hz
      have hvb : dist (F x) v < r / 4 := by
        rw [dist_comm]
        exact Metric.mem_ball.mp (connectedComponentIn_subset _ _ hv)
      have hfar : r ≤ dist (F z) (F x) := by
        by_contra hcon
        exact hsep z hz (hrsub (Metric.mem_ball.mpr (not_le.mp hcon)))
      have htri : dist (F z) (F x) ≤ dist (F z) v + dist v (F x) := dist_triangle _ _ _
      have hcomm : dist v (F x) = dist (F x) v := dist_comm _ _
      have hgoal : dist v (F z) = dist (F z) v := dist_comm _ _
      have hmin : min ρ (r / 4) ≤ r / 4 := min_le_right _ _
      rw [hgoal]
      linarith
    · exact ⟨∅, 0, fun hx' => absurd hx' hx⟩
  choose V d hVd using key
  have hcover : F '' Kc ⊆ ⋃ x ∈ Kc, V x := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.mpr ⟨x, hx,
      (hVd x hx).2.2.1 (Metric.mem_ball_self (hVd x hx).2.2.2.1)⟩
  obtain ⟨b, hbK, hbfin, hbcover⟩ :=
    (hK.image_of_continuousOn (hFc.mono hKsub)).elim_finite_subcover_image
      (fun x hx => (hVd x hx).1) hcover
  have hδpos : 0 < (insert (1 : ℝ) (hbfin.toFinset.image d)).min'
      (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact one_pos
    · obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy'
      exact (hVd x (hbK (hbfin.mem_toFinset.mp hxT))).2.2.2.1
  have hδle : ∀ x ∈ b, (insert (1 : ℝ) (hbfin.toFinset.image d)).min'
      (Finset.insert_nonempty _ _) ≤ d x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem d (hbfin.mem_toFinset.mpr hx)))
  refine ⟨_, hδpos, fun G hG hclose => ?_⟩
  have hGI : G '' (S \ B) = interior (G '' S) := (hS.image_boundary_interior hG).2
  have hGclosed : IsClosed (G '' S) :=
    (hS.isCompact.image_of_continuousOn hG.continuousOn).isClosed
  have hkey : ∀ x ∈ b, V x ⊆ interior (G '' S) := by
    intro x hxb
    have hxK : x ∈ Kc := hbK hxb
    obtain ⟨hVopen, hVconn, hball, hdpos, hmargin⟩ := hVd x hxK
    refine hVconn.subset_left_of_subset_union isOpen_interior hGclosed.isOpen_compl
      (Disjoint.mono_left interior_subset disjoint_compl_right) (fun v hv => ?_) ?_
    · by_cases hvS : v ∈ G '' S
      · refine Or.inl ?_
        obtain ⟨z, hzS, rfl⟩ := hvS
        rw [← hGI]
        refine ⟨z, ⟨hzS, fun hzB => ?_⟩, rfl⟩
        have h2 : d x ≤ dist (G z) (F z) := hmargin _ hv z hzB
        rw [dist_comm] at h2
        linarith [hδle x hxb, hclose z hzS]
      · exact Or.inr hvS
    · refine ⟨G x, hball (Metric.mem_ball.mpr ?_), ?_⟩
      · rw [dist_comm]
        exact lt_of_lt_of_le (hclose x (hKsub hxK)) (hδle x hxb)
      · rw [← hGI]
        exact ⟨x, hKS hxK, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, hmem⟩ := mem_iUnion₂.mp (hbcover ⟨x, hx, rfl⟩)
  exact hkey x₀ hx₀ hmem

end DifferentialGeometry.Topology.PiecewiseLinear
end PLCellOnStability

section PLCellPairFrontier

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLCellOn.boundary_subset_frontier_union_of_model
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {A B Ab Bb Db Ubd : Set M} (hA : IsPLCellOn 3 A Ab) (hB : IsPLCellOn 3 B Bb)
    (hD : IsPLCellOn 2 (A ∩ B) Db) (hU : IsPLCellOn 3 (A ∪ B) Ubd) :
    Db ⊆ frontier (A ∪ B) := by
  classical
  obtain ⟨P, p, u, hp, hu, hUP, -⟩ := hU
  let g := Function.invFunOn u P
  have hAU : A ⊆ u '' P := by rw [← hUP]; exact subset_union_left
  have hBU : B ⊆ u '' P := by rw [← hUP]; exact subset_union_right
  obtain ⟨a, ha, -⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAU
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_invFunOn hu hBU
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu
    (inter_subset_left.trans hAU)
  have hg : InjOn g (u '' P) := Function.invFunOn_injOn_image u P
  have hinter : g '' (A ∩ B) = g '' A ∩ g '' B := hg.image_inter hAU hBU
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' A ∩ g '' B) := hinter ▸ hq
  have hAa : IsPLBall 3 (g '' A) := ⟨a, ha⟩
  have hBb : IsPLBall 3 (g '' B) := ⟨b, hb⟩
  have hDa : g '' A ∩ g '' B ⊆ frontier (g '' A) :=
    hBb.inter_subset_frontier_of_isPLBall (show IsPLBall 2 _ from ⟨q, hq'⟩) (by decide)
  let C : Bool → Set E3 := fun i => cond i (g '' A) (g '' B)
  have hC : ∀ i, IsPLBall 3 (C i) := by
    intro i
    cases i
    · exact hBb
    · exact hAa
  have h3 : ∀ i j k : Bool, i ≠ j → k ≠ i → k ≠ j →
      Disjoint (C i ∩ C j) (C k) := by
    intro i j k hij hki hkj
    exfalso
    cases i <;> cases j <;> cases k <;> simp_all
  have hbound := image_stdSimplexBoundary_subset_frontier_iUnion hC h3
    (show (true : Bool) ≠ false by decide) hq' hDa
  have hcover : (⋃ i, C i) = P := by
    rw [← union_eq_iUnion, ← image_union, hUP]
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.leftInvOn_invFunOn hx).trans (image_id P)
  rw [hcover, ← hqb] at hbound
  have hPcompact : IsCompact P := (IsPLBall.isPolyhedron ⟨p, hp⟩).isCompact
  intro y hy
  have hyU : y ∈ u '' P := ((hD.boundary_subset.trans inter_subset_left).trans hAU) hy
  have hgy : g y ∈ frontier P := hbound ⟨y, hy, rfl⟩
  have hfr : u '' frontier P = frontier (A ∪ B) := by
    rw [hu.image_frontier_of_isCompact hPcompact, ← hUP]
  rw [← hfr]
  exact ⟨g y, hgy, hu.injOn.bijOn_image.invOn_invFunOn.2 hyU⟩

theorem IsPLCellOn.sdiff_subset_interior_union_of_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {A B Ab Bb Db Ubd : Set M} (hA : IsPLCellOn 3 A Ab) (hB : IsPLCellOn 3 B Bb)
    (hD : IsPLCellOn 2 (A ∩ B) Db) (hU : IsPLCellOn 3 (A ∪ B) Ubd) :
    (A ∩ B) \ Db ⊆ interior (A ∪ B) := by
  classical
  obtain ⟨P, p, u, hp, hu, hUP, -⟩ := hU
  let g := Function.invFunOn u P
  have hAU : A ⊆ u '' P := by rw [← hUP]; exact subset_union_left
  have hBU : B ⊆ u '' P := by rw [← hUP]; exact subset_union_right
  obtain ⟨a, ha, -⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAU
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_invFunOn hu hBU
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu
    (inter_subset_left.trans hAU)
  have hg : InjOn g (u '' P) := Function.invFunOn_injOn_image u P
  have hinter : g '' (A ∩ B) = g '' A ∩ g '' B := hg.image_inter hAU hBU
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' A ∩ g '' B) := hinter ▸ hq
  have hAa : IsPLBall 3 (g '' A) := ⟨a, ha⟩
  have hBb : IsPLBall 3 (g '' B) := ⟨b, hb⟩
  have hDa : g '' A ∩ g '' B ⊆ frontier (g '' A) :=
    hBb.inter_subset_frontier_of_isPLBall (show IsPLBall 2 _ from ⟨q, hq'⟩) (by decide)
  have hDb : g '' A ∩ g '' B ⊆ frontier (g '' B) := by
    have hq'' : IsPLBall 2 (g '' B ∩ g '' A) := by rw [inter_comm]; exact ⟨q, hq'⟩
    rw [inter_comm]
    exact hAa.inter_subset_frontier_of_isPLBall hq'' (by decide)
  have hcover : g '' A ∪ g '' B = P := by
    rw [← image_union, hUP]
    exact hu.injOn.invFunOn_image (Subset.refl P)
  have hkey := sdiff_subset_interior_union_of_inter_eq hAa hBb hq' rfl hDa hDb
  rw [hcover, ← hqb] at hkey
  rintro y ⟨hy, hyb⟩
  have hyP : y ∈ u '' P := hAU hy.1
  have hgy : g y ∈ interior P := by
    apply hkey
    refine ⟨hinter.subset ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    exact hyb (hg ((hD.boundary_subset.trans inter_subset_left).trans hAU hz) hyP hzy ▸ hz)
  rw [hUP, ← hu.image_interior]
  exact ⟨g y, hgy, hu.injOn.bijOn_image.invOn_invFunOn.2 hyP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end PLCellPairFrontier

section PLDiskChartArcSplit

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.exists_arcs_in_chart_of_boundary_partition {D DB A B : Set M}
    (hD : IsPLCellOn 2 D DB) (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = DB)
    {p q : M} (hpq : p ≠ q) (hcap : A ∩ B = {p, q})
    (hAne : (A \ {p, q}).Nonempty) (hBne : (B \ {p, q}).Nonempty)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hDc : D ⊆ c.source) :
    (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3), IsPLHomeomorphOn γ₁ (Icc 0 1) (c '' A) ∧
      γ₁ 0 = c p ∧ γ₁ 1 = c q) ∧
    ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3), IsPLHomeomorphOn γ₂ (Icc 0 1) (c '' B) ∧
      γ₂ 0 = c p ∧ γ₂ 1 = c q := by
  have hAD : A ⊆ D := subset_union_left.trans (hAB.subset.trans hD.boundary_subset)
  have hBD : B ⊆ D := subset_union_right.trans (hAB.subset.trans hD.boundary_subset)
  have hAc : A ⊆ c.source := hAD.trans hDc
  have hBc : B ⊆ c.source := hBD.trans hDc
  have hpA : p ∈ A := (hcap.symm.subset (mem_insert p {q})).1
  have hqA : q ∈ A := (hcap.symm.subset (mem_insert_of_mem p (mem_singleton q))).1
  have hpc := hAc hpA
  have hqc := hAc hqA
  have hpqi : c p ≠ c q := fun h => hpq (c.injOn hpc hqc h)
  have hAi : IsClosed (c '' A) :=
    ((hD.isCompact.of_isClosed_subset hA hAD).image_of_continuousOn
      (c.continuousOn.mono hAc)).isClosed
  have hBi : IsClosed (c '' B) :=
    ((hD.isCompact.of_isClosed_subset hB hBD).image_of_continuousOn
      (c.continuousOn.mono hBc)).isClosed
  obtain ⟨r, hr, hrb⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hcircle : IsPLSphere 1 (c '' DB) := by
    rw [hrb]
    exact ⟨r, hr.restrict isPolyhedron_stdSimplexBoundary_two fun x hx => hx.1⟩
  have hABi : c '' A ∪ c '' B = c '' DB := by rw [← image_union, hAB]
  have hcapi : c '' A ∩ c '' B = {c p, c q} := by
    have hi : c '' (A ∩ B) = c '' A ∩ c '' B := c.injOn.image_inter hAc hBc
    rw [← hi, hcap, image_pair]
  have hne : ∀ T : Set M, T ⊆ c.source → (T \ {p, q}).Nonempty →
      (c '' T \ {c p, c q}).Nonempty := by
    rintro T hTc ⟨z, hzT, hzne⟩
    refine ⟨c z, mem_image_of_mem c hzT, fun hz => hzne ?_⟩
    rcases hz with hz | hz
    · exact Or.inl (c.injOn (hTc hzT) hpc hz)
    · exact Or.inr (c.injOn (hTc hzT) hqc (mem_singleton_iff.mp hz))
  refine ⟨hcircle.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair hAi hBi hABi hpqi
    hcapi (hne A hAc hAne) (hne B hBc hBne), ?_⟩
  rw [union_comm] at hABi
  rw [inter_comm] at hcapi
  exact hcircle.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair hBi hAi hABi hpqi
    hcapi (hne B hBc hBne) (hne A hAc hAne)

end DifferentialGeometry.Topology.PiecewiseLinear
end PLDiskChartArcSplit
