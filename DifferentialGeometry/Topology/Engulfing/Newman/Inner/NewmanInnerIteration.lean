module

public import DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanLocalSaturation
public import DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanQuotientData
public import DifferentialGeometry.Topology.Engulfing.Newman.Step.NewmanPartialChartStep
public import DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerModel
public import DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachmentModel
public import DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanExpansion
public import DifferentialGeometry.Topology.SimplicialComplex.Refinement.RefinementSupport

public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

section
variable {E M : Type*} [DecidableEq E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace M] {n p q : ℕ}

omit [DecidableEq E] in
theorem exists_newman_problem_of_protected_model
    (K L C H : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hLK : L.faces ⊆ K.faces) (hCK : C.faces ⊆ K.faces) (hHK : H.faces ⊆ K.faces)
    (a : E → EuclideanSpace ℝ (Fin n))
    (ha : ∀ s ∈ C.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      EqOn a A (convexHull ℝ (s : Set E)))
    (hainj : ∀ s ∈ C.faces, InjOn a (convexHull ℝ (s : Set E)))
    (F : C(K.space, M)) (hfixed : InjOn F (Subtype.val ⁻¹' L.space))
    (hd : ∀ s ∈ K.faces, s.card ≤ p + 2)
    (hHd : ∀ s ∈ H.faces, s.card ≤ p + 1)
    {X V : Set M} (hX : IsClosed X) (hV : IsOpen V) (hXV : X ⊆ V)
    (hcovered : F '' (Subtype.val ⁻¹' H.space) ⊆ V)
    (hcodim : p + 3 ≤ n) (hconn : NewmanConnectivity M V p)
    (hdata : hasAdaptedPiecewiseLinearCharts K L F X n p)
    (b : BufferedChart M n)
    (hcoords : ∀ x : K.space, x.1 ∈ C.space →
      F x ∈ b.chart.source ∧ b.chart (F x) = a x.1)
    (hLaff : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → F x ∈ b.core →
        b.chart (F x) = A x.1)
    (B T O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : B.faces.Finite) (hT : T.faces.Finite) (hO : O.faces.Finite)
    (hTB : T.space ⊆ B.space) (hBcore : b.chart.symm '' B.space ⊆ b.core)
    (hLcovers : ∀ x : K.space, x.1 ∈ L.space → F x ∈ b.chart.source →
      b.chart (F x) ∈ B.space → x.1 ∈ C.space)
    (hTd : ∀ t ∈ T.faces, t.card ≤ q) (hqp : q ≤ p + 1)
    (hOd : ∀ t ∈ O.faces, t.card ≤ p + 1)
    (hXO : b.chart '' (X ∩ b.core) ⊆ O.space) :
    ∃ m : ℕ, ∃ N : NewmanProblem (EuclideanSpace ℝ (Fin m)) M n p q,
      ∃ π : C(K.space, N.source.space),
        (∀ x, N.map (π x) = F x) ∧ N.obstacle = X ∧ N.openSet = V ∧
        (Subtype.val ⁻¹' N.fixed.space = π '' (Subtype.val ⁻¹'
          (L.space ∪ localProtectedSet a C.space H.space B.space T.space))) ∧
        (Subtype.val ⁻¹' N.target.space = π '' (Subtype.val ⁻¹'
          (localCoveredSet a C.space H.space B.space ∪ (C.space ∩ a ⁻¹' T.space)))) ∧
        IsCompact (Subtype.val ⁻¹'
          (localCoveredSet a C.space H.space B.space ∪ (C.space ∩ a ⁻¹' T.space)) : Set K.space) := by
  classical
  obtain ⟨G, L', D, R, P, hG, hspace, -, hGdim, hL'G, hL'space, hL'ref,
    hDG, hRG, hPG, hDspace, hRspace, hPspace, -, hRdim, hPdim, hDaff, hDinj,
    -, -, -, -, -⟩ :=
    exists_global_local_saturation K L C H hK hLK hCK hHK a ha hainj B T hB hT
      (d := p + 1) hd hHd hTd hqp
  let e : G.space ≃ₜ K.space := Homeomorph.setCongr hspace
  let F' : C(G.space, M) := F.comp ⟨e, e.continuous⟩
  have hF' (x : G.space) : F' x = F (e x) := rfl
  have hcoord' (x : G.space) (hx : x.1 ∈ C.space) :
      F' x ∈ b.chart.source ∧ b.chart (F' x) = a x.1 := hcoords (e x) hx
  have hC_range : C.space ⊆ range (Subtype.val : G.space → E) := by
    intro x hx
    exact ⟨⟨x, hspace.symm ▸ DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := C) hCK hx⟩, rfl⟩
  have hDset : D.space = localProtectedSet a C.space H.space B.space T.space := hDspace
  have hRset : R.space = localCoveredSet a C.space H.space B.space := hRspace
  have hDpre : (Subtype.val ⁻¹' D.space : Set G.space) =
      localProtectedSet (a ∘ Subtype.val) (Subtype.val ⁻¹' C.space)
        (Subtype.val ⁻¹' H.space) B.space T.space := by
    rw [hDset, localProtectedSet_preimage Subtype.val a hC_range]
  have hRpre : (Subtype.val ⁻¹' R.space : Set G.space) =
      localCoveredSet (a ∘ Subtype.val) (Subtype.val ⁻¹' C.space)
        (Subtype.val ⁻¹' H.space) B.space := by
    rw [hRset, localCoveredSet_preimage Subtype.val a hC_range]
  have hsat : ∀ x : G.space, x.1 ∈ D.space → ∀ y : G.space,
      y.1 ∈ L'.space → F' y = F' x → y.1 ∈ D.space := by
    intro x hx y hy hxy
    have hx' : x ∈ localProtectedSet (a ∘ Subtype.val) (Subtype.val ⁻¹' C.space)
        (Subtype.val ⁻¹' H.space) B.space T.space := hDpre ▸ hx
    have hy' := localProtectedSet_saturated_on F' (a ∘ Subtype.val) b.chart
      hcoord' hTB (L := Subtype.val ⁻¹' L'.space)
      (fun y hy hs hb => hLcovers (e y) (hL'space ▸ hy) hs hb) x hx' y hy hxy
    change y ∈ localProtectedSet (a ∘ Subtype.val) (Subtype.val ⁻¹' C.space)
      (Subtype.val ⁻¹' H.space) B.space T.space at hy'
    rwa [← hDpre] at hy'
  have hnew : F' '' (Subtype.val ⁻¹' D.space) ⊆ b.chart.symm '' B.space := by
    rw [hDpre]
    exact localProtectedSet_image_subset F' (a ∘ Subtype.val) b.chart hcoord' hTB
  have hRcovered : F' '' (Subtype.val ⁻¹' R.space) ⊆ F' '' (Subtype.val ⁻¹' H.space) := by
    rw [hRpre]
    exact localCoveredSet_image_subset F' (a ∘ Subtype.val) b.chart hcoord'
  have hDf (x : G.space) (hx : x.1 ∈ D.space) : x.1 ∈ C.space := by
    rw [hDset] at hx
    exact hx.1
  have hfiber (x y : G.space) (hx : x.1 ∈ D.space) (hy : y.1 ∈ D.space) :
      F' x = F' y ↔ a x.1 = a y.1 := by
    have hx' := hcoord' x (hDf x hx)
    have hy' := hcoord' y (hDf y hy)
    constructor
    · intro heq
      exact hx'.2.symm.trans ((congrArg b.chart heq).trans hy'.2)
    · intro heq
      apply b.chart.injOn hx'.1 hy'.1
      exact hx'.2.trans (heq.trans hy'.2.symm)
  have hfixed' : InjOn F' (Subtype.val ⁻¹' L'.space) := by
    intro x hx y hy hxy
    apply e.injective
    exact hfixed (hL'space ▸ hx) (hL'space ▸ hy) hxy
  have hdata' : hasAdaptedPiecewiseLinearCharts G L' F' X n p :=
    hdata.refine G L' hspace hL'ref hL'space.subset F' (fun _ => rfl)
  have haff : ∀ s ∈ L'.faces ∪ D.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : G.space, x.1 ∈ convexHull ℝ (s : Set E) → F' x ∈ b.core →
        b.chart (F' x) = A x.1 := by
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, hst⟩ := hL'ref s hs
      obtain ⟨A, hA⟩ := hLaff t ht
      exact ⟨A, fun x hx hxcore => hA (e x) (hst hx) hxcore⟩
    · obtain ⟨A, hA⟩ := hDaff s hs
      refine ⟨A, fun x hx _ => ?_⟩
      exact (hcoord' x (hDf x (D.convexHull_subset_space hs hx))).2.trans (hA hx)
  obtain ⟨m, N, π₀, hfactor, hNX, hNV, hNL, hNT⟩ :=
    exists_newman_quotient_problem G L' D R P hG hL'G hDG hRG hPG a hDaff hDinj F'
      hfiber hfixed' hsat hGdim hRdim hPdim hqp
      (fun x hx => hcovered (by
        obtain ⟨y, hy, heq⟩ := hRcovered (mem_image_of_mem F' hx)
        exact ⟨e y, hy, heq⟩)) hX hV hXV hcodim hconn hdata' b
      (hnew.trans hBcore) haff
      O hO hOd hXO
  let π : C(K.space, N.source.space) := π₀.comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨m, N, π, ?_, hNX, hNV, ?_, ?_, ?_⟩
  · intro x
    exact (hfactor (e.symm x)).trans (congrArg F (e.apply_symm_apply x))
  · rw [hNL, hL'space, hDset]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, congrArg π₀ (e.symm_apply_apply x)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, hx, rfl⟩
  · rw [hNT, hRset, hPspace]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, congrArg π₀ (e.symm_apply_apply x)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, hx, rfl⟩
  · let : CompactSpace K.space := isCompact_iff_compactSpace.mp
      (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces K hK)
    rw [← hRset, ← hPspace]
    exact (((PiecewiseLinear.Approximation.isCompact_space_of_finite_faces R (hG.subset hRG)).union
      (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces P (hG.subset hPG))).isClosed.preimage
        continuous_subtype_val).isCompact


end

section
variable {E M : Type*} [DecidableEq E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace M] {n p q : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq E] in
theorem exists_simplex_step_of_protected_model
    (hlower : relativeNewmanAt M n p q)
    (K L C H : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hLK : L.faces ⊆ K.faces) (hCK : C.faces ⊆ K.faces) (hHK : H.faces ⊆ K.faces)
    (a : E → EuclideanSpace ℝ (Fin n))
    (ha : ∀ s ∈ C.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      EqOn a A (convexHull ℝ (s : Set E)))
    (hainj : ∀ s ∈ C.faces, InjOn a (convexHull ℝ (s : Set E)))
    (F : C(K.space, M)) (hfixed : InjOn F (Subtype.val ⁻¹' L.space))
    (hd : ∀ s ∈ K.faces, s.card ≤ p + 2)
    (hHd : ∀ s ∈ H.faces, s.card ≤ p + 1)
    {X V : Set M} (hX : IsClosed X) (hV : IsOpen V) (hXV : X ⊆ V)
    (hcovered : F '' (Subtype.val ⁻¹' H.space) ⊆ V)
    (hcodim : p + 3 ≤ n) (hconn : NewmanConnectivity M V p)
    (hdata : hasAdaptedPiecewiseLinearCharts K L F X n p)
    (b : BufferedChart M n)
    (hcoords : ∀ x : K.space, x.1 ∈ C.space →
      F x ∈ b.chart.source ∧ b.chart (F x) = a x.1)
    (hLaff : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → F x ∈ b.core →
        b.chart (F x) = A x.1)
    (B T O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : B.faces.Finite) (hT : T.faces.Finite) (hO : O.faces.Finite)
    (hTB : T.space ⊆ B.space) (hBcore : b.chart.symm '' B.space ⊆ b.core)
    (hLcovers : ∀ x : K.space, x.1 ∈ L.space → F x ∈ b.chart.source →
      b.chart (F x) ∈ B.space → x.1 ∈ C.space)
    (hTd : ∀ t ∈ T.faces, t.card ≤ q) (hqp : q ≤ p + 1)
    (hOd : ∀ t ∈ O.faces, t.card ≤ p + 1)
    (hXO : b.chart '' (X ∩ b.core) ⊆ O.space)
    {A B₀ U S : Set K.space} (hA : IsCompact A) (hB₀ : IsClosed B₀) (hU : IsOpen U)
    (hB₀U : B₀ ⊆ U) (hUA : U ⊆ interior A)
    (hHlocal : (Subtype.val ⁻¹' H.space : Set K.space) ∩ U ⊆ Subtype.val ⁻¹' C.space)
    (hUcoords : ∀ x ∈ U, F x ∈ b.chart.source ∧ b.chart (F x) ∈ B.space)
    (c : EuclideanSpace ℝ (Fin n)) {r r' ε : ℝ} (hrr' : r < r')
    (hr' : closedBall c r' ⊆ b.chart.target)
    (hsource : ∀ x ∈ A, F x ∈ b.chart.source)
    (hrange : ∀ x ∈ A, b.chart (F x) ∈ closedBall c r)
    (s : SimplexSplit ι) (v : ι → EuclideanSpace ℝ (Fin n))
    (hv : AffineIndependent ℝ v)
    (hσ : convexHull ℝ (range v) ⊆ b.chart.target)
    (hTσ : T.space ⊆ convexHull ℝ (range v))
    (hσimage : convexHull ℝ (range v) ⊆ a '' C.space)
    (hTcolumns : s.columnSaturation v hv T.space = T.space)
    (hFS : F '' S ⊆ b.chart.symm '' convexHull ℝ (range v))
    (hbuffer : F ⁻¹' (b.chart.symm '' convexHull ℝ (range v)) ⊆ B₀)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (hWbounded : Bornology.IsBounded W) (hWa : closure W ⊆ b.chart.target)
    (hmoving : convexHull ℝ (range v) \ s.lowerRoof v ⊆ W)
    (hattach : b.chart.symm ⁻¹' (X ∪ F '' (Subtype.val ⁻¹' H.space)) ∩
      convexHull ℝ (range v) ⊆ s.lowerRoof v ∪ T.space)
    (hroof : b.chart.symm '' s.lowerRoof v ⊆ F '' (Subtype.val ⁻¹' H.space))
    (hε : 0 < ε) :
    ∃ (G : C(K.space, M)) (h : M ≃ₜ M),
      EqOn G F (Subtype.val ⁻¹' L.space) ∧ EqOn G F B₀ ∧
      (∀ x, dist (G x) (F x) < ε) ∧
      X ∪ G '' ((Subtype.val ⁻¹' H.space) ∪ S) ⊆ h '' V ∧
      IsCompact (closure {x | h x ≠ x}) ∧
      EqOn G F (Subtype.val ⁻¹' localProtectedSet a C.space H.space B.space T.space) := by
  classical
  let D : Set K.space := Subtype.val ⁻¹' localProtectedSet a C.space H.space B.space T.space
  let R : Set K.space := Subtype.val ⁻¹'
    (localCoveredSet a C.space H.space B.space ∪ (C.space ∩ a ⁻¹' T.space))
  have hC_range : C.space ⊆ range (Subtype.val : K.space → E) := by
    intro x hx
    exact ⟨⟨x, DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := C) hCK hx⟩, rfl⟩
  have hcoord' : ∀ x ∈ (Subtype.val ⁻¹' C.space : Set K.space),
      F x ∈ b.chart.source ∧ b.chart (F x) = (a ∘ Subtype.val) x := hcoords
  have hRset : R = localCoveredSet (a ∘ Subtype.val)
      (Subtype.val ⁻¹' C.space) (Subtype.val ⁻¹' H.space) B.space ∪
        ((Subtype.val ⁻¹' C.space) ∩ (a ∘ Subtype.val) ⁻¹' T.space) := by
    rw [localCoveredSet_preimage Subtype.val a hC_range]
    rfl
  have hDset : D = localProtectedSet (a ∘ Subtype.val)
      (Subtype.val ⁻¹' C.space) (Subtype.val ⁻¹' H.space) B.space T.space :=
    (localProtectedSet_preimage Subtype.val a hC_range).symm
  have hlocal : R ∩ U ⊆ D := by
    rw [hRset, hDset]
    exact local_target_inter_subset_protected_of_local_cover F (a ∘ Subtype.val) b.chart
      hcoord' hHlocal hUcoords
  obtain ⟨m, N, π, hfactor, hNX, hNV, hNfixed, hNtarget, hRcompact⟩ :=
    exists_newman_problem_of_protected_model K L C H hK hLK hCK hHK a ha hainj
      F hfixed hd hHd hX hV hXV hcovered hcodim hconn hdata b hcoords hLaff
      B T O hB hT hO hTB hBcore hLcovers hTd hqp hOd hXO
  have hπfixed : ∀ x ∈ ((Subtype.val ⁻¹' L.space) ∪ D) ∪ (R ∩ U),
      (π x).1 ∈ N.fixed.space := by
    intro x hx
    have hx' : x ∈ Subtype.val ⁻¹'
        (L.space ∪ localProtectedSet a C.space H.space B.space T.space) :=
      hx.elim (fun h => h) (fun h => Or.inr (hlocal h))
    have hmem := mem_image_of_mem π hx'
    rw [← hNfixed] at hmem
    exact hmem
  have hπtarget : ∀ x ∈ R, (π x).1 ∈ N.target.space := by
    intro x hx
    have hmem := mem_image_of_mem π hx
    rw [← hNtarget] at hmem
    exact hmem
  have hconclusion : ∀ δ : ℝ, 0 < δ →
      newmanConclusion N.source N.fixed N.target N.map X V δ := by
    intro δ hδ
    have h := hlower (EuclideanSpace ℝ (Fin m)) N δ hδ
    change newmanConclusion N.source N.fixed N.target N.map N.obstacle N.openSet δ at h
    rwa [hNX, hNV] at h
  have hTimage : T.space ⊆ (a ∘ Subtype.val) '' (Subtype.val ⁻¹' C.space : Set K.space) := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hσimage (hTσ ht)
    exact ⟨⟨x, DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := C) hCK hx⟩, hx, hxt⟩
  have hattach' : b.chart.symm ⁻¹' (X ∪ F '' R) ∩ convexHull ℝ (range v) ⊆
      s.lowerRoof v ∪ T.space := by
    rw [hRset]
    exact localTargetSet_attachment F (a ∘ Subtype.val) b.chart hcoord'
      hTimage hTσ hσ hattach
  have hroofcolumns : b.chart.symm '' (s.lowerRoof v ∪ T.space) ⊆ F '' (R ∩ U) := by
    rw [hRset]
    exact localTargetSet_roof_columns F (a ∘ Subtype.val) b.chart hcoord'
      hTimage hTσ (s.lowerRoof_subset_simplex v) hroof (hbuffer.trans hB₀U)
  have hroof' : b.chart.symm '' s.lowerRoof v ⊆ X ∪ F '' (R ∩ U) :=
    (image_mono subset_union_left).trans (hroofcolumns.trans subset_union_right)
  have hcolumns' : b.chart.symm '' s.columnSaturation v hv T.space ⊆ X ∪ F '' (R ∩ U) := by
    rw [hTcolumns]
    exact (image_mono subset_union_right).trans (hroofcolumns.trans subset_union_right)
  have havoid : Disjoint (F '' (R \ U)) (b.chart.symm '' convexHull ℝ (range v)) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    exact hx.2 (hB₀U (hbuffer hy))
  obtain ⟨G, h, hfix, -, hnear, hcover, hcompact, hBfix⟩ :=
    exists_simplex_step_of_lower_quotient_partial_chart N.source N.fixed N.target N.map
      π F hfactor hRcompact hX hV hπfixed hπtarget b.chart hA hB₀ hU hB₀U hUA
      c hrr' hr' hsource hrange s v hv b.chart
      (fun x hx => hbuffer (hFS (mem_image_of_mem F hx))) hFS havoid
      (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces T hT) hW hWbounded hWa hσ hmoving
      hattach' hroof' hcolumns' hconclusion hε
  refine ⟨G, h, hfix.mono subset_union_left, hBfix, hnear, ?_, hcompact,
    hfix.mono subset_union_right⟩
  apply subset_trans _ hcover
  apply union_subset_union_right
  apply image_mono
  apply union_subset_union_left
  intro x hx
  exact Or.inl (Or.inl hx)


end

section
variable {E M : Type*} [DecidableEq E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace M] {n p q : ℕ}
    {K L H : SimplicialComplex ℝ E} {F : C(K.space, M)} {X : Set M}
    {raw : E → EuclideanSpace ℝ (Fin n)} {Y : Set E}

theorem NewmanInnerModel.exists_cell_step (d : NewmanInnerModel K L H F X raw Y p)
    (hlower : relativeNewmanAt M n p q) (hqp : q ≤ p)
    (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ p + 2)
    (hX : IsClosed X) (hp : p + 3 ≤ n)
    (hdata : hasAdaptedPiecewiseLinearCharts K L F X n p)
    (hfixed : InjOn F (Subtype.val ⁻¹' L.space))
    (Q : SimplicialComplex ℝ E) (hQK : Q.faces ⊆ K.faces)
    (hQd : ∀ s ∈ Q.faces, s.card ≤ p + 1)
    (hHQ : H.space ⊆ Q.space) (hQHY : Q.space ⊆ H.space ∪ Y)
    (σ B : Finset E) (hσK : σ ∈ K.faces) (hσd : σ.card ≤ q + 2)
    (hattach : DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachment Q.space σ B) (hσY : convexHull ℝ (σ : Set E) ⊆ Y)
    (g : C(K.space, M)) (hg : d.good g)
    {V : Set M} (hV : IsOpen V) (hconn : NewmanConnectivity M V p)
    (hcover : X ∪ g '' (Subtype.val ⁻¹' Q.space) ⊆ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g' : C(K.space, M)) (G : M ≃ₜ M), d.good g' ∧
      EqOn g' g (Subtype.val ⁻¹' L.space) ∧
      (∀ x, dist (g' x) (g x) < ε) ∧
      X ∪ g' '' (Subtype.val ⁻¹' (Q.space ∪ convexHull ℝ (σ : Set E))) ⊆ G '' V ∧
      IsCompact (closure {x | G x ≠ x}) := by
  classical
  obtain ⟨δ, hδ, hmargin⟩ := d.exists_near_margin hK hg.2
  obtain ⟨Aσ, hAσ⟩ := d.affine σ hσK
  let m := hattach.affineModel raw Aσ hAσ (d.injective σ hσK)
  let : Nonempty σ := m.nonempty_index
  let v : σ → EuclideanSpace ℝ (Fin n) := fun i => raw i.val
  have hshape : convexHull ℝ (range v) = raw '' convexHull ℝ (σ : Set E) := m.simplex_eq
  have hσrawY : convexHull ℝ (range v) ⊆ raw '' Y := hshape.subset.trans (image_mono hσY)
  have hσtarget : convexHull ℝ (range v) ⊆ d.chart.chart.target :=
    hσrawY.trans (fun _ h => (d.block_image h).1.1)
  have hgL : EqOn g F (Subtype.val ⁻¹' L.space) := hg.1.mono (preimage_mono subset_union_left)
  have hgC : EqOn g F (Subtype.val ⁻¹' d.localComplex.space) :=
    hg.1.mono (preimage_mono subset_union_right)
  have hcoords (x : K.space) (hx : x.val ∈ d.localComplex.space) :
      g x ∈ d.chart.chart.source ∧ d.chart.chart (g x) = raw x.val := by
    rw [hgC hx]
    exact d.coordinates x hx
  have hQlocal : (Subtype.val ⁻¹' Q.space : Set K.space) ∩ d.blendSource ⊆
      Subtype.val ⁻¹' d.localComplex.space := by
    rintro x ⟨hxQ, hxU⟩
    rcases hQHY hxQ with hxH | hxY
    · exact d.covered_blend ⟨hxH, hxU⟩
    · exact d.block_local hxY
  obtain ⟨hsource, hrange, hUcoords, hbufferY⟩ := d.control g hg.2
  have hHcoords (x : K.space) (hx : x.val ∈ Q.space)
      (hxσ : g x ∈ d.chart.chart.symm '' convexHull ℝ (range v)) :
      d.chart.chart (g x) = raw x.val := by
    have hxB := hbufferY (image_mono hσrawY hxσ)
    exact (hcoords x (hQlocal ⟨hx, d.fixed_blend hxB⟩)).2
  have hroofRaw : raw '' (Q.space ∩ convexHull ℝ (σ : Set E)) ⊆ m.split.lowerRoof v := by
    rw [hattach.intersection]
    exact m.lowerRoof_eq.symm.subset
  obtain ⟨T, hT, hTd, hTσ, hTcolumns, hbound⟩ :=
    d.gp.exists_exceptional_columns hK hp hqp Q hQK hQd d.jointObstacle
      d.jointObstacle_faces d.jointObstacle_dimension g d.chart.chart X
      ⟨σ, hσK⟩ hσd m.split v m.independent hshape hσtarget hHcoords hroofRaw
      (fun x hx => d.jointObstacle_contains ⟨hx.1, hσrawY hx.2⟩)
      (d.shared_avoids ⟨σ, hσK⟩ hσY)
  have hfixedg : InjOn g (Subtype.val ⁻¹' L.space) := by
    intro x hx y hy hxy
    apply hfixed hx hy
    rwa [← hgL hx, ← hgL hy]
  have hLaff : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → g x ∈ d.chart.core →
        d.chart.chart (g x) = A x.val := by
    intro s hs
    obtain ⟨A, hA⟩ := d.fixed_affine s hs
    refine ⟨A, fun x hx hxcore => ?_⟩
    have heq := hgL (L.convexHull_subset_space hs hx)
    rw [heq] at hxcore ⊢
    exact hA x hx hxcore
  have hLcovers (x : K.space) (hxL : x.val ∈ L.space)
      (hxsource : g x ∈ d.chart.chart.source) (hxcut : d.chart.chart (g x) ∈ d.cut.space) :
      x.val ∈ d.localComplex.space := by
    rw [hgL hxL] at hxsource hxcut
    exact d.fixed_covers x hxL hxsource hxcut
  have hroof : d.chart.chart.symm '' m.split.lowerRoof v ⊆
      g '' (Subtype.val ⁻¹' Q.space) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [m.lowerRoof_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxσ := DifferentialGeometry.Topology.SimplicialComplex.Expansion.simplexRoof_subset σ B hx
    have hxK := K.convexHull_subset_space hσK hxσ
    have hc := hcoords ⟨x, hxK⟩ (d.block_local (hσY hxσ))
    exact ⟨⟨x, hxK⟩, hattach.roof_subset hx,
      (d.chart.chart.left_inv hc.1).symm.trans (congrArg d.chart.chart.symm hc.2)⟩
  have hFS : g '' (Subtype.val ⁻¹' convexHull ℝ (σ : Set E)) ⊆
      d.chart.chart.symm '' convexHull ℝ (range v) := by
    rintro _ ⟨x, hx, rfl⟩
    have hc := hcoords x (d.block_local (hσY hx))
    refine ⟨raw x.val, hshape.symm ▸ mem_image_of_mem raw hx, ?_⟩
    exact (congrArg d.chart.chart.symm hc.2).symm.trans (d.chart.chart.left_inv hc.1)
  obtain ⟨g', G, hfixL, hfixB, hnear, hcover', hcompact, hfixD⟩ :=
    exists_simplex_step_of_protected_model hlower K L d.localComplex Q hK hLK
      d.local_subcomplex hQK raw (fun s hs => d.affine s (d.local_subcomplex hs))
      (fun s hs => d.injective s (d.local_subcomplex hs)) g hfixedg hd hQd hX hV
      (subset_union_left.trans hcover) (subset_union_right.trans hcover) hp hconn
      (hdata.withMap g (fun x hx => hgL hx)) d.chart hcoords hLaff
      d.cut T d.obstacle d.cut_finite hT d.obstacle_finite
      (hTσ.trans (hσrawY.trans (fun _ h => (d.block_image h).1.2))) d.cut_core
      hLcovers hTd (hqp.trans (Nat.le_succ p)) d.obstacle_dimension d.obstacle_contains
      d.outer_compact d.fixed_closed d.blend_open d.fixed_blend d.blend_outer hQlocal
      hUcoords d.center d.radii_lt d.outer_target hsource hrange m.split v m.independent
      hσtarget hTσ (hσrawY.trans (image_mono d.block_local)) hTcolumns hFS
      (fun _ h => hbufferY (image_mono hσrawY h)) d.support_open d.support_bounded
      d.support_target (sdiff_subset.trans (hσrawY.trans (fun _ h => (d.block_image h).2)))
      hbound hroof (lt_min hε hδ)
  have hfixC : EqOn g' g (Subtype.val ⁻¹' d.localComplex.space) := by
    have hDpre := localProtectedSet_preimage (Subtype.val : K.space → E) raw
      (C := d.localComplex.space) (H := Q.space) (B := d.cut.space) (T := T.space)
      (fun x hx => ⟨⟨x, DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := d.localComplex) d.local_subcomplex hx⟩, rfl⟩)
    have hD' : EqOn g' g (localProtectedSet (raw ∘ Subtype.val)
        (Subtype.val ⁻¹' d.localComplex.space) (Subtype.val ⁻¹' Q.space) d.cut.space T.space) := by
      rw [hDpre]
      exact hfixD
    apply eqOn_local_model_of_saturated_fixed hfixL hfixB hD'
    · intro x hx
      rcases d.local_covered hx with (hxL | hxH) | hxY
      · exact Or.inl (Or.inl hxL)
      · exact Or.inl (Or.inr (hHQ hxH))
      · exact Or.inr (d.block_fixed hxY)
    · rintro _ ⟨x, ⟨⟨hxC, hxL⟩, hxQ⟩, rfl⟩
      exact d.local_raw_cut ⟨x.val, ⟨⟨hxC, hxL⟩, hQHY hxQ⟩, rfl⟩
  have hgood : d.good g' := by
    refine ⟨?_, hmargin g' (fun x => (hnear x).trans_le (min_le_right _ _))⟩
    intro x hx
    rcases hx with hxL | hxC
    · exact (hfixL hxL).trans (hgL hxL)
    · exact (hfixC hxC).trans (hgC hxC)
  exact ⟨g', G, hgood, hfixL, fun x => (hnear x).trans_le (min_le_left _ _),
    hcover', hcompact⟩


end

section
variable {E M : Type*} [DecidableEq E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace M] {n p q : ℕ}
    {K L H : SimplicialComplex ℝ E} {F : C(K.space, M)} {X : Set M}
    {raw : E → EuclideanSpace ℝ (Fin n)} {Y : Set E}

theorem NewmanInnerModel.exists_engulfing (d : NewmanInnerModel K L H F X raw Y p)
    (hlower : relativeNewmanAt M n p q) (hqp : q ≤ p)
    (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces) (hHK : H.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ p + 2)
    (hHd : ∀ s ∈ H.faces, s.card ≤ p + 1)
    (hX : IsClosed X) (hp : p + 3 ≤ n)
    (hdata : hasAdaptedPiecewiseLinearCharts K L F X n p)
    (hfixed : InjOn F (Subtype.val ⁻¹' L.space))
    {U : Set M} (hU : IsOpen U) (hconn : NewmanConnectivity M U p)
    (hstart : X ∪ F '' (Subtype.val ⁻¹' H.space) ⊆ U)
    (hYpoly : DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K Y)
    (hYdim : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ Y → s.card ≤ q + 2)
    (hexp : DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K H.space (H.space ∪ Y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : C(K.space, M)) (G : M ≃ₜ M), d.good g ∧
      EqOn g F (Subtype.val ⁻¹' L.space) ∧
      (∀ x, dist (g x) (F x) < ε) ∧
      X ∪ g '' (Subtype.val ⁻¹' (H.space ∪ (Y ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space))) ⊆ G '' U ∧
      IsCompact (closure {x | G x ≠ x}) := by
  classical
  obtain ⟨J, hJK, hJspace⟩ := hYpoly
  have hdich (s : Finset E) (hs : s ∈ K.faces)
      (hsHY : convexHull ℝ (s : Set E) ⊆ H.space ∪ Y) :
      convexHull ℝ (s : Set E) ⊆ H.space ∨ convexHull ℝ (s : Set E) ⊆ Y := by
    rw [← hJspace] at hsHY ⊢
    exact (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines.refl K).convexHull_subset_or_of_subset_union hHK hJK hs hsHY
  have hstep : mapSkeletalSimplexStep K L X U d.good H.space (H.space ∪ Y) p q := by
    intro C σ B _hCcompact hCpoly hHC _hCK hCp hσ hσd ha hregion g G hg hcover η hη
    rcases hdich σ hσ (subset_union_right.trans hregion) with hσH | hσY
    · refine ⟨g, Homeomorph.refl M, hg, fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro x
        simpa only [dist_self] using hη
      · intro y hy
        apply (show G '' U ⊆ (Homeomorph.refl M) '' (G '' U) from fun z hz => ⟨z, hz, rfl⟩)
        apply hcover
        rcases hy with hy | ⟨x, hx, rfl⟩
        · exact Or.inl hy
        · exact Or.inr ⟨x, hx.elim id (fun hx => hHC (hσH hx.1)), rfl⟩
      · simp
    · obtain ⟨Q, hQK, hQspace, hQd⟩ := hCpoly.exists_of_subset_skeleton hCp
      have hHQ : H.space ⊆ Q.space := by rwa [hQspace]
      have hQHY : Q.space ⊆ H.space ∪ Y := by
        rw [hQspace]
        exact subset_union_left.trans hregion
      have haQ : DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachment Q.space σ B := by rwa [hQspace]
      have hcoverQ : X ∪ g '' (Subtype.val ⁻¹' Q.space) ⊆ G '' U := by rwa [hQspace]
      obtain ⟨g', G', hg', hfix, hnear, hnew, hcompact⟩ :=
        d.exists_cell_step hlower hqp hK hLK hd hX hp hdata hfixed Q hQK hQd hHQ hQHY
          σ B hσ hσd haQ hσY g hg (G.isOpenMap _ hU) (hconn.image G) hcoverQ hη
      refine ⟨g', G', hg', fun x hx => hfix hx, hnear, ?_, hcompact⟩
      rw [hQspace] at hnew
      exact (union_subset_union_right X (image_mono
        (preimage_mono (union_subset_union_right C inter_subset_left)))).trans hnew
  have hHpoly : DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K H.space := .of_faces_subset hHK
  have hHYK : H.space ∪ Y ⊆ K.space :=
    union_subset (DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := H) hHK)
      (d.block_local.trans (DifferentialGeometry.Topology.PiecewiseLinear.space_mono_of_faces_subset (K := K) (L := d.localComplex) d.local_subcomplex))
  have hHsk : H.space ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).convexHull_subset_space ⟨hHK hs, hHd s hs⟩ hxs
  have hbound : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ H.space ∪ Y →
      convexHull ℝ (s : Set E) ⊆ H.space ∨ s.card ≤ q + 2 := by
    intro s hs hsub
    exact (hdich s hs hsub).imp_right (hYdim s hs)
  obtain ⟨g, G, hg, hfix, hnear, hcover, hcompact⟩ :=
    exists_map_engulfing_of_skeletal_expansion K L hK F X U d.good d.good_initial hqp
      hstep hexp (hHpoly.isCompact hK) hHpoly hHYK subset_rfl hHsk hbound hstart hε
  refine ⟨g, G, hg, fun x hx => hfix x hx, hnear, ?_, hcompact⟩
  have heq : skeletalCovered K H.space (H.space ∪ Y) q =
      H.space ∪ (Y ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space) := by
    ext x
    simp only [skeletalCovered, mem_union, mem_inter_iff]
    tauto
  rwa [heq] at hcover


end

end DifferentialGeometry.Topology.Engulfing
