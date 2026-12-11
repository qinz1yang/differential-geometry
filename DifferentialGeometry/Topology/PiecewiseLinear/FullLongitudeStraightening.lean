module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.ReturningArcComponent
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialZero
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism

public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section FaceBoundaryExtension

open Set


open Classical in
theorem exists_isPLHomeomorphOn_finite_ball_union_of_boundary_maps
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι]
    {n : ℕ} {P : ι → Set E} {Q : ι → Set F}
    {r : ι → (Fin (n + 2) → ℝ) → E} {s : ι → (Fin (n + 2) → ℝ) → F}
    (hr : ∀ i, IsPLHomeomorphOn (r i) (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (P i))
    (hs : ∀ i, IsPLHomeomorphOn (s i) (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (Q i))
    (hPinter : ∀ i j, i ≠ j → P i ∩ P j ⊆ r i '' stdSimplexBoundary (n + 1))
    (hQinter : ∀ i j, i ≠ j → Q i ∩ Q j ⊆ s i '' stdSimplexBoundary (n + 1))
    {φ : E → F}
    (hφ : IsPLHomeomorphOn φ (⋃ i, r i '' stdSimplexBoundary (n + 1))
      (⋃ i, s i '' stdSimplexBoundary (n + 1)))
    (hφrim : ∀ i, φ '' (r i '' stdSimplexBoundary (n + 1)) =
      s i '' stdSimplexBoundary (n + 1)) :
    ∃ H : E → F, IsPLHomeomorphOn H (⋃ i, P i) (⋃ i, Q i) ∧
      EqOn H φ (⋃ i, r i '' stdSimplexBoundary (n + 1)) ∧
      ∀ i, H '' P i = Q i := by
  let J : ι → Set E := fun i => r i '' stdSimplexBoundary (n + 1)
  let L : ι → Set F := fun i => s i '' stdSimplexBoundary (n + 1)
  have hJpoly (i : ι) : IsPolyhedron (J i) :=
    (hr i).isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJP (i : ι) : J i ⊆ P i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hr i).bijOn.mapsTo hx.1
  have hLQ (i : ι) : L i ⊆ Q i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hs i).bijOn.mapsTo hx.1
  have hφi (i : ι) : IsPLHomeomorphOn φ (J i) (L i) := by
    have h := hφ.restrict (hJpoly i) (subset_iUnion J i)
    rwa [hφrim i] at h
  choose f hf hfix using fun i =>
    exists_isPLHomeomorphOn_of_stdSimplexBoundary (hr i) (hs i) (hφi i)
  have hcompat (i j : ι) : EqOn (f i) (f j) (P i ∩ P j) := by
    intro x hx
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact (hfix i (hPinter i j hij hx)).trans
        (hfix j (hPinter j i hij.symm ⟨hx.2, hx.1⟩)).symm
  have hmeet (i j : ι) : f i '' (P i ∩ P j) = Q i ∩ Q j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [inter_self, inter_self, (hf i).image_eq]
    have hsource : P i ∩ P j = J i ∩ J j := by
      apply Subset.antisymm
      · exact fun x hx => ⟨hPinter i j hij hx, hPinter j i hij.symm ⟨hx.2, hx.1⟩⟩
      · exact inter_subset_inter (hJP i) (hJP j)
    have htarget : Q i ∩ Q j = L i ∩ L j := by
      apply Subset.antisymm
      · exact fun x hx => ⟨hQinter i j hij hx, hQinter j i hij.symm ⟨hx.2, hx.1⟩⟩
      · exact inter_subset_inter (hLQ i) (hLQ j)
    rw [(show EqOn (f i) φ (P i ∩ P j) from
      (hfix i).mono (hPinter i j hij)).image_eq, hsource, htarget,
      hφ.bijOn.injOn.image_inter (subset_iUnion J i) (subset_iUnion J j), hφrim i, hφrim j]
  obtain ⟨H, hH, hHi⟩ := exists_isPLHomeomorphOn_iUnion
    (fun i => (show IsPLBall (n + 1) (P i) from ⟨r i, hr i⟩).isPolyhedron)
    hf hcompat hmeet
  refine ⟨H, hH, ?_, fun i => (hHi i).image_eq.trans (hf i).image_eq⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (hHi i (hJP i hi)).trans (hfix i hi)

end FaceBoundaryExtension

section SpanningPairCrosscut

open Set


theorem exists_spanning_pair_returning_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P A : Set E} {T₀ T₁ : Set (E × ℝ)} {α β : ℝ → E × ℝ} {δ : ℝ → E}
    {a b : ℝ} {x y : E} (hab : a < b)
    (hα : IsPLHomeomorphOn α (Icc 0 1) T₀)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) T₁)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A)
    (hα₀ : α 0 = (x, a)) (hα₁ : α 1 = (x, b))
    (hβ₀ : β 0 = (y, a)) (hβ₁ : β 1 = (y, b))
    (hδ₀ : δ 0 = x) (hδ₁ : δ 1 = y)
    (hT₀ : T₀ ⊆ P ×ˢ Icc a b) (hT₁ : T₁ ⊆ P ×ˢ Icc a b) (hAP : A ⊆ P)
    (hT₀a : T₀ ∩ (P ×ˢ ({a} : Set ℝ)) = {(x, a)})
    (hT₀b : T₀ ∩ (P ×ˢ ({b} : Set ℝ)) = {(x, b)})
    (hT₁a : T₁ ∩ (P ×ˢ ({a} : Set ℝ)) = {(y, a)})
    (hT₁b : T₁ ∩ (P ×ˢ ({b} : Set ℝ)) = {(y, b)})
    (hdis : Disjoint T₀ T₁) :
    let U := (T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∪ T₁
    ∃ γ : ℝ → E × ℝ, IsPLHomeomorphOn γ (Icc 0 1) U ∧
      γ 0 = (x, b) ∧ γ 1 = (y, b) ∧ U ⊆ P ×ˢ Icc a b ∧
      U ∩ (P ×ˢ ({b} : Set ℝ)) = {(x, b), (y, b)} ∧
      U ∩ (P ×ˢ ({a} : Set ℝ)) = A ×ˢ ({a} : Set ℝ) := by
  have hxA : x ∈ A := hδ₀ ▸ hδ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hyA : y ∈ A := hδ₁ ▸ hδ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hxT : (x, a) ∈ T₀ := hα₀ ▸ hα.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hyT : (y, a) ∈ T₁ := hβ₀ ▸ hβ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hA : IsPolyhedron A :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ).isPolyhedron
  have hδa : IsPLHomeomorphOn (fun t => (δ t, a)) (Icc 0 1)
      (A ×ˢ ({a} : Set ℝ)) := hδ.trans (hA.isPLHomeomorphOn_prod_const a)
  have hmeet₀ : T₀ ∩ (A ×ˢ ({a} : Set ℝ)) = {(x, a)} := by
    apply Subset.antisymm
    · exact fun z hz => hT₀a.subset ⟨hz.1, hAP hz.2.1, hz.2.2⟩
    · rintro z rfl
      exact ⟨hxT, hxA, rfl⟩
  have hmeet₁ : (A ×ˢ ({a} : Set ℝ)) ∩ T₁ = {(y, a)} := by
    apply Subset.antisymm
    · exact fun z hz => hT₁a.subset ⟨hz.2, hAP hz.1.1, hz.1.2⟩
    · rintro z rfl
      exact ⟨⟨hyA, rfl⟩, hyT⟩
  obtain ⟨l, hl, hl₀, -, hl₁⟩ := exists_isPLHomeomorphOn_Icc_concat
    (isPLHomeomorphOn_comp_one_sub hα) hδa (by simp only [sub_self, hα₀, hδ₀])
    (by simpa only [sub_self, hα₀] using hmeet₀)
  have hlend : l 1 = (y, a) := hl₁.trans (congrArg (fun z => (z, a)) hδ₁)
  have hmeet : (T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∩ T₁ = {l 1} := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hmeet₁, hlend]
  obtain ⟨γ, hγ, hγ₀, -, hγ₁⟩ := exists_isPLHomeomorphOn_Icc_concat hl hβ
    (hβ₀.trans hlend.symm) hmeet
  refine ⟨γ, hγ, ?_, hγ₁.trans hβ₁, ?_, ?_, ?_⟩
  · simpa only [sub_zero, hα₁] using hγ₀.trans hl₀
  · refine union_subset (union_subset hT₀ ?_) hT₁
    rintro z ⟨hzA, hza⟩
    have hza' : z.2 = a := hza
    exact ⟨hAP hzA, hza'.symm ▸ ⟨le_rfl, hab.le⟩⟩
  · apply Subset.antisymm
    · rintro z ⟨(hz₀ | hzA) | hz₁, hzb⟩
      · exact Or.inl (hT₀b.subset ⟨hz₀, hzb⟩)
      · exact (hab.ne (hzA.2.symm.trans hzb.2)).elim
      · exact Or.inr (hT₁b.subset ⟨hz₁, hzb⟩)
    · rintro z (rfl | rfl)
      · have hx := hT₀b.symm.subset (mem_singleton (x, b))
        exact ⟨Or.inl (Or.inl hx.1), hx.2⟩
      · have hy := hT₁b.symm.subset (mem_singleton (y, b))
        exact ⟨Or.inr hy.1, hy.2⟩
  · apply Subset.antisymm
    · rintro z ⟨(hz₀ | hzA) | hz₁, hza⟩
      · have hz : z = (x, a) := hT₀a.subset ⟨hz₀, hza⟩
        exact hz ▸ ⟨hxA, rfl⟩
      · exact hzA
      · have hz : z = (y, a) := hT₁a.subset ⟨hz₁, hza⟩
        exact hz ▸ ⟨hyA, rfl⟩
    · exact fun z hz => ⟨Or.inl (Or.inr hz), hAP hz.1, hz.2⟩

end SpanningPairCrosscut

section LateralFaceDisk

open Set


theorem exists_crosscut_disk_with_cap_contact
    {D C A : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsPLBall 2 D) (hC : IsPLBall 2 C) (hCD : C ⊆ D)
    (hA : IsPLBall 1 A) {p q : EuclideanSpace ℝ (Fin 2)}
    (hcut : Schoenflies.IsCrosscut (frontier D) A p q)
    (hCA : Disjoint (interior C) A) :
    ∃ F B : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 F ∧ IsPLBall 1 B ∧ F ⊆ D ∧ F ∩ C = A ∩ C ∧
      frontier F = A ∪ B ∧ F ∩ frontier D = B ∧
      ∀ Z : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected Z → Z ⊆ D →
        Disjoint Z A → (Z ∩ C).Nonempty → Disjoint F Z := by
  obtain ⟨U, V, hU, hV, hcover, hmeet, hUF, hVF, hAU, hAV, hUB, hVB, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA hcut
  have hUD : U ⊆ D := subset_union_left.trans hcover.subset
  have hVD : V ⊆ D := subset_union_right.trans hcover.subset
  have hfront (F : Set (EuclideanSpace ℝ (Fin 2))) (hF : IsPLBall 2 F) (hFD : F ⊆ D)
      (hFA : frontier F ⊆ frontier D ∪ A) (hAF : A ⊆ frontier F) :
      frontier F = A ∪ (F ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      rcases hFA hx with hxD | hxA
      · exact Or.inr ⟨hF.isPolyhedron.isClosed.frontier_subset hx, hxD⟩
      · exact Or.inl hxA
    · rintro x (hxA | hxD)
      · exact hAF hxA
      · exact ⟨subset_closure hxD.1, fun hx => hxD.2.2 (interior_mono hFD hx)⟩
  have havoid (F V : Set (EuclideanSpace ℝ (Fin 2))) (hF : IsClosed F) (hV : IsClosed V)
      (hcover : F ∪ V = D) (hmeet : F ∩ V = A) (hCV : C ⊆ V)
      (Z : Set (EuclideanSpace ℝ (Fin 2))) (hZ : IsPreconnected Z) (hZD : Z ⊆ D)
      (hZA : Disjoint Z A) (hZC : (Z ∩ C).Nonempty) : Disjoint F Z := by
    obtain ⟨a, haZ, haC⟩ := hZC
    refine disjoint_left.mpr fun x hxF hxZ => ?_
    obtain ⟨y, hyZ, hyFV⟩ := isPreconnected_closed_iff.mp hZ F V hF hV
      (hZD.trans hcover.symm.subset) ⟨x, hxZ, hxF⟩ ⟨a, haZ, hCV haC⟩
    exact disjoint_left.mp hZA hyZ (hmeet.subset hyFV)
  rcases hside C hC hCD hCA with hCU | hCV
  · refine ⟨V, V ∩ frontier D, hV, hVB, hVD, ?_, hfront V hV hVD hVF hAV, rfl, ?_⟩
    · exact Subset.antisymm
        (fun x hx => ⟨hmeet.subset ⟨hCU hx.2, hx.1⟩, hx.2⟩)
        (fun x hx => ⟨(hmeet.symm.subset hx.1).2, hx.2⟩)
    · exact havoid V U hV.isPolyhedron.isClosed hU.isPolyhedron.isClosed
        ((union_comm V U).trans hcover) ((inter_comm V U).trans hmeet) hCU
  · refine ⟨U, U ∩ frontier D, hU, hUB, hUD, ?_, hfront U hU hUD hUF hAU, rfl, ?_⟩
    · exact Subset.antisymm
        (fun x hx => ⟨hmeet.subset ⟨hx.1, hCV hx.2⟩, hx.2⟩)
        (fun x hx => ⟨(hmeet.symm.subset hx.1).1, hx.2⟩)
    · exact havoid U V hU.isPolyhedron.isClosed hV.isPolyhedron.isClosed hcover hmeet hCV

theorem IsPLHomeomorphOn.exists_crosscut_disk_with_cap_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D C A : Set E} {r c : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hc : IsPLHomeomorphOn c (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) C) (hCD : C ⊆ D)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hAD : A ⊆ D)
    (hends : A ∩ r '' stdSimplexBoundary 2 = {γ 0, γ 1})
    (hCA : C ∩ A ⊆ c '' stdSimplexBoundary 2) :
    ∃ (F B : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ D ∧ F ∩ C = A ∩ C ∧ q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ r '' stdSimplexBoundary 2 = B ∧
      ∀ Z : Set E, IsPreconnected Z → Z ⊆ D → Disjoint Z A →
        (Z ∩ C).Nonempty → Disjoint F Z := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hC : IsPLBall 2 C := ⟨c, hc⟩
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_disk_coordinates hD
  let R := closure (Schoenflies.inside J)
  have hR : IsPLBall 2 R := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hrimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = J := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary.trans
      (frontier_closure_inside_of_isPLSphere_one hJ)
  have hσC := hσ.restrict hC.isPolyhedron hCD
  have hσA := hσ.restrict hA.isPolyhedron hAD
  have hC' : IsPLBall 2 (σ '' C) := hC.of_isPLHomeomorphOn hσC
  have hA' : IsPLBall 1 (σ '' A) := hA.of_isPLHomeomorphOn hσA
  have hC'R : σ '' C ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hCD)
  have hdis : Disjoint (interior (σ '' C)) (σ '' A) := by
    apply disjoint_left.mpr
    intro x hx
    rintro ⟨y, hy, hyx⟩
    obtain ⟨z, hz, hzx⟩ := interior_subset hx
    have hzy := hσ.bijOn.injOn (hCD hz) (hAD hy) (hzx.trans hyx.symm)
    have hyC : y ∈ C := hzy ▸ hz
    have hybd := hCA ⟨hyC, hy⟩
    have hxfront : x ∈ frontier (σ '' C) := by
      rw [← (hc.trans hσC).image_stdSimplexBoundary, image_comp]
      exact ⟨y, hybd, hyx⟩
    exact hxfront.2 hx
  have hcut := isCrosscut_image_of_disk_arc hJ hσ hσrim hrimD hγ hAD hends
  rw [← frontier_closure_inside_of_isPLSphere_one hJ] at hcut
  obtain ⟨F, B, hF, hB, hFR, hFC, hfrontF, hFB, havoid⟩ :=
    DifferentialGeometry.Topology.PiecewiseLinear.exists_crosscut_disk_with_cap_contact
      hR hC' hC'R hA' hcut hdis
  have hBR : B ⊆ R := hFB ▸ (inter_subset_left.trans hFR)
  let τ := Function.invFunOn σ D
  have hτ : IsPLHomeomorphOn τ R D := hσ.symm
  have hτF := hτ.restrict hF.isPolyhedron hFR
  have hτB := hτ.restrict hB.isPolyhedron hBR
  have hτimage (S : Set E) (hSD : S ⊆ D) : τ '' (σ '' S) = S := by
    rw [← image_comp]
    exact (show EqOn (τ ∘ σ) id S from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.1 (hSD hx)).image_eq.trans (image_id S)
  have hτrim : τ '' frontier R = r '' stdSimplexBoundary 2 := by
    rw [frontier_closure_inside_of_isPLSphere_one hJ, ← hσrim]
    exact hτimage _ hrimD
  have hA'R : σ '' A ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hAD)
  obtain ⟨q, hq⟩ := hF
  refine ⟨τ '' F, τ '' B, τ ∘ q, hq.trans hτF, hB.of_isPLHomeomorphOn hτB,
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hFR), ?_, ?_, ?_, ?_⟩
  · rw [← hτimage C hCD, ← hτ.bijOn.injOn.image_inter hFR hC'R, hFC,
      hτ.bijOn.injOn.image_inter hA'R hC'R, hτimage A hAD]
  · rw [image_comp, hq.image_stdSimplexBoundary, hfrontF, image_union, hτimage A hAD]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hFR hR.isPolyhedron.isClosed.frontier_subset,
      hFB]
  · intro Z hZ hZD hZA hZC
    have hσZ : IsPreconnected (σ '' Z) :=
      hZ.image _ (hσ.isPiecewiseAffineOn.continuousOn.mono hZD)
    have hσZD : σ '' Z ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hZD)
    have hσZA : Disjoint (σ '' Z) (σ '' A) := by
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      have heq := hσ.bijOn.injOn (hAD hy) (hZD hx) hyx
      exact disjoint_left.mp hZA hx (heq ▸ hy)
    have hσZC : ((σ '' Z) ∩ (σ '' C)).Nonempty := by
      obtain ⟨x, hxZ, hxC⟩ := hZC
      exact ⟨σ x, mem_image_of_mem _ hxZ, mem_image_of_mem _ hxC⟩
    have hdis := havoid (σ '' Z) hσZ hσZD hσZA hσZC
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxZ
    exact disjoint_left.mp hdis hx
      ⟨τ x, hxZ, hσ.bijOn.invOn_invFunOn.2 (hFR hx)⟩

theorem exists_lateral_disk_of_crosscut
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {A : Set (E × ℝ)} {γ : ℝ → E × ℝ} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hAside : A ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hends : A ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {γ 0, γ 1}) :
    ∃ (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b ∧
      q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B ∧
      F ∩ (P ×ˢ ({a} : Set ℝ)) = A ∩ (P ×ˢ ({a} : Set ℝ)) ∧
      ∀ Z : Set (E × ℝ), IsPreconnected Z →
        Z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b → Disjoint Z A →
        (Z ∩ (P ×ˢ ({a} : Set ℝ))).Nonempty → Disjoint F Z := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space := hKP.symm ▸ hr
  have hJ : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKP).symm
  have hD := isPLBall_prism_bottom_union_side K hK hab
  rw [hKP, hJ] at hD
  obtain ⟨d, hd⟩ := hD
  have hrim : d '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ) := by
    apply IsPLHomeomorphOn.image_stdSimplexBoundary_prism_bottom_union_side_of_complex K hK hrK hab
    rwa [hKP]
  let c : (Fin 3 → ℝ) → E × ℝ := fun z => (r z, a)
  have hc : IsPLHomeomorphOn c (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ×ˢ ({a} : Set ℝ)) :=
    hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hAD : A ⊆ P ×ˢ ({a} : Set ℝ) ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b :=
    hAside.trans subset_union_right
  have hCA : (P ×ˢ ({a} : Set ℝ)) ∩ A ⊆ c '' stdSimplexBoundary 2 := by
    intro z hz
    obtain ⟨w, hw, hwr⟩ := (hAside hz.2).1
    exact ⟨w, hw, Prod.ext hwr hz.1.2.symm⟩
  obtain ⟨F, B, q, hq, hB, hFD, hFC, hqbd, hFB, havoid⟩ :=
    hd.exists_crosscut_disk_with_cap_contact hc subset_union_left hγ hAD
      (hrim.symm ▸ hends) hCA
  refine ⟨F, B, q, hq, hB, ?_, hqbd, hrim ▸ hFB, hFC, ?_⟩
  · intro z hz
    rcases hFD hz with hzbase | hzside
    · exact hAside (hFC.subset ⟨hz, hzbase⟩).1
    · exact hzside
  · intro Z hZ hZside hZA hZC
    exact havoid Z hZ (hZside.trans subset_union_right) hZA hZC

theorem exists_lateral_disk_between_spanning_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {T₀ T₁ : Set (E × ℝ)} {α β : ℝ → E × ℝ} {δ : ℝ → E}
    {a b : ℝ} {x y : E} (hab : a < b)
    (hα : IsPLHomeomorphOn α (Icc 0 1) T₀)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) T₁)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A)
    (hα₀ : α 0 = (x, a)) (hα₁ : α 1 = (x, b))
    (hβ₀ : β 0 = (y, a)) (hβ₁ : β 1 = (y, b))
    (hδ₀ : δ 0 = x) (hδ₁ : δ 1 = y)
    (hT₀ : T₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hT₁ : T₁ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hAP : A ⊆ r '' stdSimplexBoundary 2)
    (hT₀a : T₀ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({a} : Set ℝ)) = {(x, a)})
    (hT₀b : T₀ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {(x, b)})
    (hT₁a : T₁ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({a} : Set ℝ)) = {(y, a)})
    (hT₁b : T₁ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {(y, b)})
    (hdis : Disjoint T₀ T₁) :
    let U := (T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∪ T₁
    ∃ (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b ∧
      q '' stdSimplexBoundary 2 = U ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B ∧
      F ∩ (P ×ˢ ({a} : Set ℝ)) = A ×ˢ ({a} : Set ℝ) ∧
      U ∩ B = {(x, b), (y, b)} ∧
      ∀ Z : Set (E × ℝ), IsPreconnected Z →
        Z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b → Disjoint Z U →
        (Z ∩ (P ×ˢ ({a} : Set ℝ))).Nonempty → Disjoint F Z := by
  obtain ⟨γ, hγ, hγ₀, hγ₁, hU, hUb, hUa⟩ :=
    exists_spanning_pair_returning_arc hab hα hβ hδ hα₀ hα₁ hβ₀ hβ₁ hδ₀ hδ₁
      hT₀ hT₁ hAP hT₀a hT₀b hT₁a hT₁b hdis
  have hends : ((T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∪ T₁) ∩
      ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {γ 0, γ 1} := by
    rw [hγ₀, hγ₁]
    exact hUb
  obtain ⟨F, B, q, hq, hB, hFside, hqbd, hFb, hFa, havoid⟩ :=
    exists_lateral_disk_of_crosscut hr hab hγ hU hends
  have hrP : r '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  have hUa' : ((T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∪ T₁) ∩ (P ×ˢ ({a} : Set ℝ)) =
      A ×ˢ ({a} : Set ℝ) := by
    apply Subset.antisymm
    · intro z hz
      exact hUa.subset ⟨hz.1, (hU hz.1).1, hz.2.2⟩
    · intro z hz
      exact ⟨(hUa.symm.subset hz).1, hrP (hAP hz.1), hz.2⟩
  have hUF : (T₀ ∪ (A ×ˢ ({a} : Set ℝ))) ∪ T₁ ⊆ F :=
    (subset_union_left.trans hqbd.symm.subset).trans
      ((image_mono (fun _ hx => by exact hx.1)).trans hq.image_eq.subset)
  refine ⟨F, B, q, hq, hB, hFside, hqbd, hFb, hFa.trans hUa', ?_, havoid⟩
  rw [← hUb, ← hFb, ← inter_assoc, inter_eq_left.mpr hUF]

end LateralFaceDisk

section LateralFaceMatching

open Set


theorem IsPLHomeomorphOn.top_arc_eq_of_disjoint_spanning_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P C A : Set E} {δ : ℝ → E} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A)
    (hPC : P ⊆ C) {x y : P} (hδ₀ : δ 0 = x) (hδ₁ : δ 1 = y)
    {a b : ℝ} {Z : P → Set (E × ℝ)}
    (hZ : ∀ z, IsPreconnected (Z z)) (hZside : ∀ z, Z z ⊆ P ×ˢ Icc a b)
    (hZa : ∀ z, Z z ∩ (P ×ˢ ({a} : Set ℝ)) = {((z : E), a)})
    (hZb : ∀ z, ((z : E), b) ∈ Z z)
    (hdis : Pairwise fun z w => Disjoint (Z z) (Z w))
    {F B : Set (E × ℝ)} (hB : IsPreconnected B)
    (hFB : F ∩ (P ×ˢ ({b} : Set ℝ)) = B)
    (hxB : ((x : E), b) ∈ B) (hyB : ((y : E), b) ∈ B)
    (havoid : ∀ W : Set (E × ℝ), IsPreconnected W → W ⊆ P ×ˢ Icc a b →
      Disjoint W ((Z x ∪ (A ×ˢ ({a} : Set ℝ))) ∪ Z y) →
      (W ∩ (C ×ˢ ({a} : Set ℝ))).Nonempty → Disjoint F W) :
    B = A ×ˢ ({b} : Set ℝ) ∧ ∀ z : P, (z : E) ∉ A → Disjoint F (Z z) := by
  have hxA : (x : E) ∈ A := hδ₀ ▸ hδ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hyA : (y : E) ∈ A := hδ₁ ▸ hδ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hout (z : P) (hz : (z : E) ∉ A) : Disjoint F (Z z) := by
    have hzx : z ≠ x := fun heq => hz (heq.symm ▸ hxA)
    have hzy : z ≠ y := fun heq => hz (heq.symm ▸ hyA)
    have hZA : Disjoint (Z z) (A ×ˢ ({a} : Set ℝ)) := by
      apply disjoint_left.mpr
      intro w hwZ hwA
      have heq : w = ((z : E), a) := (hZa z).subset ⟨hwZ, (hZside z hwZ).1, hwA.2⟩
      have hwz : w.1 = (z : E) := congrArg Prod.fst heq
      exact hz (hwz ▸ hwA.1)
    apply havoid (Z z) (hZ z) (hZside z)
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hdis hzx, hZA⟩, hdis hzy⟩)
    exact ⟨((z : E), a), ((hZa z).symm.subset rfl).1, hPC z.2, rfl⟩
  have hBA : B ⊆ A ×ˢ ({b} : Set ℝ) := by
    intro w hw
    have hwF := (hFB.symm.subset hw).1
    have hwP := (hFB.symm.subset hw).2
    refine ⟨?_, hwP.2⟩
    by_contra hwA
    let z : P := ⟨w.1, hwP.1⟩
    have hwZ : w ∈ Z z := by
      have heq : ((z : E), b) = w := Prod.ext rfl hwP.2.symm
      exact heq ▸ hZb z
    exact disjoint_left.mp (hout z hwA) hwF hwZ
  have hA : IsPolyhedron A :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ).isPolyhedron
  have hδb : IsPLHomeomorphOn (fun t => (δ t, b)) (Icc 0 1) (A ×ˢ ({b} : Set ℝ)) :=
    hδ.trans (hA.isPLHomeomorphOn_prod_const b)
  exact ⟨hδb.eq_of_preconnected_of_mem_endpoints hB hBA
    (hδ₀.symm ▸ hxB) (hδ₁.symm ▸ hyB), hout⟩

theorem exists_lateral_disk_with_matching_rim_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {Z : (r '' stdSimplexBoundary 2) → Set (E × ℝ)}
    (hZ : ∀ z, IsPreconnected (Z z))
    (hZside : ∀ z, Z z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hZa : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({a} : Set ℝ)) = {((z : E), a)})
    (hZb : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {((z : E), b)})
    (hdis : Pairwise fun z w => Disjoint (Z z) (Z w))
    {x y : r '' stdSimplexBoundary 2} {α β : ℝ → E × ℝ} {δ : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (Z x))
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (Z y))
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A)
    (hα₀ : α 0 = ((x : E), a)) (hα₁ : α 1 = ((x : E), b))
    (hβ₀ : β 0 = ((y : E), a)) (hβ₁ : β 1 = ((y : E), b))
    (hδ₀ : δ 0 = x) (hδ₁ : δ 1 = y) (hAP : A ⊆ r '' stdSimplexBoundary 2) :
    ∃ (F : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b ∧
      q '' stdSimplexBoundary 2 =
        ((Z x ∪ (A ×ˢ ({a} : Set ℝ))) ∪ Z y) ∪ (A ×ˢ ({b} : Set ℝ)) ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = A ×ˢ ({b} : Set ℝ) ∧
      F ∩ (P ×ˢ ({a} : Set ℝ)) = A ×ˢ ({a} : Set ℝ) ∧
      ∀ z : r '' stdSimplexBoundary 2, (z : E) ∉ A → Disjoint F (Z z) := by
  have hxy : x ≠ y := by
    intro heq
    exact zero_ne_one (hδ.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (hδ₀.trans ((congrArg Subtype.val heq).trans hδ₁.symm)))
  obtain ⟨F, B, q, hq, hF, hside, hbd, htop, hbottom, hcorners, havoid⟩ :=
    exists_lateral_disk_between_spanning_arcs hr hab hα hβ hδ hα₀ hα₁ hβ₀ hβ₁ hδ₀ hδ₁
      (hZside x) (hZside y) hAP (hZa x) (hZb x) (hZa y) (hZb y) (hdis hxy)
  have hrP : r '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (fun _ hx => by exact hx.1)).trans hr.image_eq.subset
  obtain ⟨hB, hout⟩ := hδ.top_arc_eq_of_disjoint_spanning_family hrP hδ₀ hδ₁ hZ hZside hZa
    (fun z => ((hZb z).symm.subset rfl).1) hdis hF.isConnected.isPreconnected htop
    ((hcorners.symm.subset (Or.inl rfl)).2) ((hcorners.symm.subset (Or.inr rfl)).2) havoid
  exact ⟨F, q, hq, hside, hB ▸ hbd, htop.trans hB, hbottom, hout⟩

end LateralFaceMatching

section LateralFaceCover

open Set


theorem exists_complementary_lateral_disks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P A₀ A₁ : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {Z : (r '' stdSimplexBoundary 2) → Set (E × ℝ)}
    (hZ : ∀ z, IsPreconnected (Z z))
    (hZside : ∀ z, Z z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hZa : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({a} : Set ℝ)) = {((z : E), a)})
    (hZb : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {((z : E), b)})
    (hdis : Pairwise fun z w => Disjoint (Z z) (Z w))
    (hcover : ⋃ z, Z z = (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    {x y : r '' stdSimplexBoundary 2} {α β : ℝ → E × ℝ} {δ₀ δ₁ : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (Z x))
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (Z y))
    (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) A₀)
    (hδ₁ : IsPLHomeomorphOn δ₁ (Icc 0 1) A₁)
    (hα₀ : α 0 = ((x : E), a)) (hα₁ : α 1 = ((x : E), b))
    (hβ₀ : β 0 = ((y : E), a)) (hβ₁ : β 1 = ((y : E), b))
    (hδ₀₀ : δ₀ 0 = x) (hδ₀₁ : δ₀ 1 = y)
    (hδ₁₀ : δ₁ 0 = x) (hδ₁₁ : δ₁ 1 = y)
    (hAcover : A₀ ∪ A₁ = r '' stdSimplexBoundary 2)
    (hAinter : A₀ ∩ A₁ = {(x : E), (y : E)}) :
    ∃ (F₀ F₁ : Set (E × ℝ)) (q₀ q₁ : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F₀ ∧
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F₁ ∧
      F₀ ∪ F₁ = (r '' stdSimplexBoundary 2) ×ˢ Icc a b ∧ F₀ ∩ F₁ = Z x ∪ Z y ∧
      q₀ '' stdSimplexBoundary 2 =
        ((Z x ∪ (A₀ ×ˢ ({a} : Set ℝ))) ∪ Z y) ∪ (A₀ ×ˢ ({b} : Set ℝ)) ∧
      q₁ '' stdSimplexBoundary 2 =
        ((Z x ∪ (A₁ ×ˢ ({a} : Set ℝ))) ∪ Z y) ∪ (A₁ ×ˢ ({b} : Set ℝ)) ∧
      F₀ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = A₀ ×ˢ ({b} : Set ℝ) ∧
      F₁ ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = A₁ ×ˢ ({b} : Set ℝ) ∧
      F₀ ∩ (P ×ˢ ({a} : Set ℝ)) = A₀ ×ˢ ({a} : Set ℝ) ∧
      F₁ ∩ (P ×ˢ ({a} : Set ℝ)) = A₁ ×ˢ ({a} : Set ℝ) ∧
      (∀ z : r '' stdSimplexBoundary 2, (z : E) ∉ A₀ → Disjoint F₀ (Z z)) ∧
      (∀ z : r '' stdSimplexBoundary 2, (z : E) ∉ A₁ → Disjoint F₁ (Z z)) := by
  classical
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  have hA₀P : A₀ ⊆ r '' stdSimplexBoundary 2 := subset_union_left.trans hAcover.subset
  have hA₁P : A₁ ⊆ r '' stdSimplexBoundary 2 := subset_union_right.trans hAcover.subset
  obtain ⟨F₀, q₀, hq₀, hF₀side, hq₀bd, hF₀top, hF₀bottom, hF₀out⟩ :=
    exists_lateral_disk_with_matching_rim_arcs hr hab hZ hZside hZa hZb hdis hα hβ hδ₀
      hα₀ hα₁ hβ₀ hβ₁ hδ₀₀ hδ₀₁ hA₀P
  obtain ⟨F₁, q₁, hq₁, hF₁side, hq₁bd, hF₁top, hF₁bottom, hF₁out⟩ :=
    exists_lateral_disk_with_matching_rim_arcs hr hab hZ hZside hZa hZb hdis hα hβ hδ₁
      hα₀ hα₁ hβ₀ hβ₁ hδ₁₀ hδ₁₁ hA₁P
  have hF₀ : IsPLBall 2 F₀ := ⟨q₀, hq₀⟩
  have hF₁ : IsPLBall 2 F₁ := ⟨q₁, hq₁⟩
  have hZsub (A : Set E) (F : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ)
      (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F)
      (hbd : q '' stdSimplexBoundary 2 =
        ((Z x ∪ (A ×ˢ ({a} : Set ℝ))) ∪ Z y) ∪ (A ×ˢ ({b} : Set ℝ))) : Z x ∪ Z y ⊆ F := by
    have hbF : q '' stdSimplexBoundary 2 ⊆ F :=
      (image_mono (fun _ hx => by exact hx.1)).trans hq.image_eq.subset
    rw [hbd] at hbF
    intro z hz
    exact hbF (Or.inl (hz.elim (fun hx => Or.inl (Or.inl hx)) Or.inr))
  have hZ₀ := hZsub A₀ F₀ q₀ hq₀ hq₀bd
  have hZ₁ := hZsub A₁ F₁ q₁ hq₁ hq₁bd
  have hinter : F₀ ∩ F₁ = Z x ∪ Z y := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨z, hpZ⟩ := mem_iUnion.mp (hcover.symm.subset (hF₀side hp.1))
      have hz₀ : (z : E) ∈ A₀ := by
        by_contra hz
        exact disjoint_left.mp (hF₀out z hz) hp.1 hpZ
      have hz₁ : (z : E) ∈ A₁ := by
        by_contra hz
        exact disjoint_left.mp (hF₁out z hz) hp.2 hpZ
      rcases hAinter.subset ⟨hz₀, hz₁⟩ with hzx | hzy
      · have heq : z = x := Subtype.ext hzx
        exact Or.inl (heq ▸ hpZ)
      · have heq : z = y := Subtype.ext hzy
        exact Or.inr (heq ▸ hpZ)
    · exact fun p hp => ⟨hZ₀ hp, hZ₁ hp⟩
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space := hKP.symm ▸ hr
  have hJ : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKP).symm
  let C := P ×ˢ ({a} : Set ℝ)
  let D := C ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b
  have hD : IsPLBall 2 D := by
    have h := isPLBall_prism_bottom_union_side K hK hab
    rwa [hKP, hJ] at h
  obtain ⟨d, hd⟩ := hD
  have hD : IsPLBall 2 D := ⟨d, hd⟩
  have hDboundary : d '' stdSimplexBoundary 2 =
      (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ) := by
    apply IsPLHomeomorphOn.image_stdSimplexBoundary_prism_bottom_union_side_of_complex K hK hrK hab
    rwa [hKP]
  have hC : IsPLBall 2 C :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hF₀D : F₀ ⊆ D := hF₀side.trans subset_union_right
  have hF₁D : F₁ ⊆ D := hF₁side.trans subset_union_right
  have hA₀ : IsPLBall 1 A₀ := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hδ₀
  have hCF₀ : IsPLBall 1 (C ∩ F₀) := by
    rw [inter_comm, hF₀bottom]
    exact hA₀.of_isPLHomeomorphOn (hA₀.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hCF₀ball := isPLBall_union_of_inter_isPLBall_one_in_ball hD hC hF₀
    subset_union_left hF₀D hCF₀
  have hxy : x ≠ y := by
    intro heq
    exact zero_ne_one (hδ₀.bijOn.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (hδ₀₀.trans ((congrArg Subtype.val heq).trans hδ₀₁.symm)))
  obtain ⟨γ, hγ, -, -, -, -, -⟩ :=
    exists_spanning_pair_returning_arc hab hα hβ hδ₁ hα₀ hα₁ hβ₀ hβ₁ hδ₁₀ hδ₁₁
      (hZside x) (hZside y) hA₁P (hZa x) (hZb x) (hZa y) (hZb y) (hdis hxy)
  have hglue : (C ∪ F₀) ∩ F₁ = (Z x ∪ (A₁ ×ˢ ({a} : Set ℝ))) ∪ Z y := by
    rw [union_inter_distrib_right, inter_comm C F₁, hF₁bottom, hinter]
    exact (union_left_comm _ _ _).trans (union_assoc _ _ _).symm
  have hgluePL : IsPLBall 1 ((C ∪ F₀) ∩ F₁) := by
    rw [hglue]
    exact (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  have hwhole : IsPLBall 2 ((C ∪ F₀) ∪ F₁) :=
    isPLBall_union_of_inter_isPLBall_one_in_ball hD hCF₀ball hF₁
      (union_subset subset_union_left hF₀D) hF₁D hgluePL
  obtain ⟨L, hLfin, hLD⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLD.symm ▸ hD
  have hwholeD : (C ∪ F₀) ∪ F₁ ⊆ L.space :=
    (union_subset (union_subset subset_union_left hF₀D) hF₁D).trans hLD.symm.subset
  have hwholebd : (boundaryComplex 2 L).space ⊆ (C ∪ F₀) ∪ F₁ := by
    rw [← hd.image_stdSimplexBoundary_eq_boundaryComplex L hLD, hDboundary, ← hAcover,
      union_prod]
    exact union_subset
      (fun p hp => Or.inl (Or.inr ((hF₀top.symm.subset hp).1)))
      (fun p hp => Or.inr ((hF₁top.symm.subset hp).1))
  have hwholeEq : (C ∪ F₀) ∪ F₁ = D :=
    (eq_of_isPLBall_of_boundaryComplex_subset L hL hwhole hwholeD hwholebd).trans hLD
  have hfaces : F₀ ∪ F₁ = (r '' stdSimplexBoundary 2) ×ˢ Icc a b := by
    apply Subset.antisymm (union_subset hF₀side hF₁side)
    intro p hp
    by_cases hpa : p.2 = a
    · rcases hAcover.symm.subset hp.1 with hp₀ | hp₁
      · exact Or.inl ((hF₀bottom.symm.subset ⟨hp₀, hpa⟩).1)
      · exact Or.inr ((hF₁bottom.symm.subset ⟨hp₁, hpa⟩).1)
    · rcases hwholeEq.symm.subset (Or.inr hp) with (hpC | hp₀) | hp₁
      · exact (hpa hpC.2).elim
      · exact Or.inl hp₀
      · exact Or.inr hp₁
  exact ⟨F₀, F₁, q₀, q₁, hq₀, hq₁, hfaces, hinter, hq₀bd, hq₁bd,
    hF₀top, hF₁top, hF₀bottom, hF₁bottom, hF₀out, hF₁out⟩

end LateralFaceCover

section SpanningArcBoundaryMap

open Set


open Classical in
theorem exists_isPLHomeomorphOn_rims_and_spanning_arcs
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {P : Set E} (hP : IsPolyhedron P) {a : ι → E} (ha : ∀ i, a i ∈ P)
    {A : ι → Set (E × ℝ)} {γ : ι → ℝ → E × ℝ}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i))
    (hγ0 : ∀ i, γ i 0 = (a i, 0)) (hγ1 : ∀ i, γ i 1 = (a i, 1))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hrim : ∀ i, A i ∩ (P ×ˢ ({0, 1} : Set ℝ)) = {(a i, 0), (a i, 1)}) :
    ∃ φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn φ
        ((P ×ˢ ({0, 1} : Set ℝ)) ∪ ⋃ i, ({a i} ×ˢ Icc (0 : ℝ) 1))
        ((P ×ˢ ({0, 1} : Set ℝ)) ∪ ⋃ i, A i) ∧
      EqOn φ id (P ×ˢ ({0, 1} : Set ℝ)) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → φ (a i, t) = γ i t := by
  let R := P ×ˢ ({0, 1} : Set ℝ)
  let V : ι → Set (E × ℝ) := fun i => {a i} ×ˢ Icc (0 : ℝ) 1
  let f : ι → E × ℝ → E × ℝ := fun i x => γ i x.2
  have hR : IsPolyhedron R := hP.prod
    ((isHPolytope_singleton (0 : ℝ)).isPolyhedron.union
      (isHPolytope_singleton (1 : ℝ)).isPolyhedron)
  have hV (i : ι) : IsPolyhedron (V i) :=
    (isHPolytope_singleton (a i)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hf (i : ι) : IsPLHomeomorphOn (f i) (V i) (A i) := by
    have hs := (isPiecewiseAffineOn_of_affine
      (LinearMap.snd ℝ E ℝ).toAffineMap isOpen_univ).mono_of_isPolyhedron (hV i)
      (subset_univ _)
    have hpl := (hγ i).isPiecewiseAffineOn.comp hs
    change IsPiecewiseAffineOn (f i) (V i ∩ Prod.snd ⁻¹' Icc 0 1) at hpl
    rw [inter_eq_left.mpr (show V i ⊆ Prod.snd ⁻¹' Icc 0 1 from fun _ hx => hx.2)] at hpl
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (hV i) hpl
    refine ⟨fun x hx => (hγ i).bijOn.mapsTo hx.2, ?_, ?_⟩
    · intro x hx y hy hxy
      exact Prod.ext (hx.1.trans hy.1.symm) ((hγ i).bijOn.injOn hx.2 hy.2 hxy)
    · intro y hy
      obtain ⟨t, ht, hty⟩ := (hγ i).bijOn.surjOn hy
      exact ⟨(a i, t), ⟨rfl, ht⟩, hty⟩
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hi : (a i, (0 : ℝ)) ∈ A i :=
      hγ0 i ▸ (hγ i).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    have hj : (a j, (0 : ℝ)) ∈ A j :=
      hγ0 j ▸ (hγ j).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    exact disjoint_left.mp (hdis hne) hi (hij.symm ▸ hj)
  have hVdis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij (hinj (hx.1.symm.trans hy.1))
  obtain ⟨g, hg, hgi⟩ := exists_isPLHomeomorphOn_iUnion hV hf
    (fun i j x hx => by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · exact (disjoint_left.mp (hVdis hij) hx.1 hx.2).elim)
    (fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · rw [inter_self, inter_self, (hf i).image_eq]
      · rw [(hVdis hij).inter_eq, (hdis hij).inter_eq, image_empty])
  have hVr (i : ι) : V i ∩ R = {(a i, 0), (a i, 1)} := by
    ext x
    constructor
    · rintro ⟨hx, _, ht | ht⟩
      · exact Or.inl (Prod.ext hx.1 ht)
      · exact Or.inr (Prod.ext hx.1 ht)
    · rintro (rfl | rfl)
      · exact ⟨⟨rfl, le_rfl, zero_le_one⟩, ha i, Or.inl rfl⟩
      · exact ⟨⟨rfl, zero_le_one, le_rfl⟩, ha i, Or.inr rfl⟩
  have hfix : EqOn g id (R ∩ ⋃ i, V i) := by
    rintro x ⟨hxR, hxV⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
    rw [hgi i hi]
    rcases (hVr i).subset ⟨hi, hxR⟩ with rfl | rfl
    · exact hγ0 i
    · exact hγ1 i
  have hinter : R ∩ (⋃ i, V i) = R ∩ ⋃ i, A i := by
    rw [inter_iUnion, inter_iUnion]
    congr 1
    funext i
    rw [inter_comm R (V i), hVr, inter_comm R (A i), hrim]
  obtain ⟨φ, hφ, hφR, hφg⟩ := exists_isPLHomeomorphOn_union hR
    (IsPolyhedron.iUnion hV) hR.isPLHomeomorphOn_id hg hfix.symm
    (by rw [← hinter]; exact surjOn_id _)
  refine ⟨φ, hφ, hφR, ?_⟩
  intro i t ht
  have hmem : (a i, t) ∈ V i := ⟨rfl, ht⟩
  exact (hφg (mem_iUnion.mpr ⟨i, hmem⟩)).trans (hgi i hmem)

end SpanningArcBoundaryMap

section Rectangle

open Set


theorem exists_isPLHomeomorphOn_rectangle_of_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {δ : ℝ → E} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) :
    ∃ r : (Fin 3 → ℝ) → E × ℝ,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (A ×ˢ Icc (0 : ℝ) 1) ∧
      r '' stdSimplexBoundary 2 =
        ({δ 0, δ 1} ×ˢ Icc (0 : ℝ) 1) ∪ (A ×ˢ ({0, 1} : Set ℝ)) := by
  obtain ⟨r, hr⟩ := isPLBall_unit_square
  have hprod : IsPLHomeomorphOn (Prod.map δ id)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (A ×ˢ Icc (0 : ℝ) 1) :=
    hδ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  refine ⟨Prod.map δ id ∘ r, hr.trans hprod, ?_⟩
  rw [image_comp, hr.image_stdSimplexBoundary_eq_frontier_real_prod, frontier_prod_eq,
    frontier_Icc zero_le_one, isClosed_Icc.closure_eq, image_union,
    prodMap_image_prod, prodMap_image_prod]
  simp only [image_pair, hδ.image_eq, id_eq, image_id']
  exact union_comm _ _

end Rectangle

section MarkedLateralStraightening

open Set


theorem exists_lateral_straightening_of_two_disk_faces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {A : Fin 2 → Set E} {δ : Fin 2 → ℝ → E} {a : Fin 2 → E}
    (hδ : ∀ i, IsPLHomeomorphOn (δ i) (Icc 0 1) (A i))
    (hδ₀ : ∀ i, δ i 0 = a 0) (hδ₁ : ∀ i, δ i 1 = a 1)
    (hAcover : A 0 ∪ A 1 = P) (hAmeet : A 0 ∩ A 1 = {a 0, a 1})
    {T F : Fin 2 → Set (E × ℝ)} {γ : Fin 2 → ℝ → E × ℝ}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (T i))
    (hγ₀ : ∀ i, γ i 0 = (a i, 0)) (hγ₁ : ∀ i, γ i 1 = (a i, 1))
    (hTdis : Disjoint (T 0) (T 1))
    (hTrim : ∀ i, T i ∩ (P ×ˢ ({0, 1} : Set ℝ)) = {(a i, 0), (a i, 1)})
    {s : Fin 2 → (Fin 3 → ℝ) → E × ℝ}
    (hs : ∀ i, IsPLHomeomorphOn (s i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (F i))
    (hsrim : ∀ i, s i '' stdSimplexBoundary 2 =
      (T 0 ∪ T 1) ∪ (A i ×ˢ ({0, 1} : Set ℝ)))
    (hFcover : F 0 ∪ F 1 = P ×ˢ Icc (0 : ℝ) 1)
    (hFmeet : F 0 ∩ F 1 = T 0 ∪ T 1) :
    ∃ H : E × ℝ → E × ℝ,
      IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn H id (P ×ˢ ({0, 1} : Set ℝ)) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → H (a i, t) = γ i t) ∧
      ∀ i, H '' (A i ×ˢ Icc (0 : ℝ) 1) = F i := by
  classical
  have hunion (B : Fin 2 → Set (E × ℝ)) : (⋃ i, B i) = B 0 ∪ B 1 := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  have hApoly (i : Fin 2) : IsPolyhedron (A i) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hδ i)).isPolyhedron
  have hP : IsPolyhedron P := hAcover ▸ (hApoly 0).union (hApoly 1)
  have hAP (i : Fin 2) : A i ⊆ P := by
    fin_cases i
    · exact hAcover ▸ subset_union_left
    · exact hAcover ▸ subset_union_right
  have ha (i : Fin 2) : a i ∈ P := by
    fin_cases i
    · exact hAP 0 (hδ₀ 0 ▸ (hδ 0).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩)
    · exact hAP 0 (hδ₁ 0 ▸ (hδ 0).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩)
  have hdis : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hTdis
    · exact hTdis.symm
    · exact (hij rfl).elim
  obtain ⟨φ, hφ, hφfix, hφγ⟩ :=
    exists_isPLHomeomorphOn_rims_and_spanning_arcs hP ha hγ hγ₀ hγ₁ hdis hTrim
  choose r hr hrim using fun i => exists_isPLHomeomorphOn_rectangle_of_arc (hδ i)
  have hrim' (i : Fin 2) : r i '' stdSimplexBoundary 2 =
      ({a 0, a 1} ×ˢ Icc (0 : ℝ) 1) ∪ (A i ×ˢ ({0, 1} : Set ℝ)) := by
    rw [hrim i, hδ₀ i, hδ₁ i]
  have hsource : (⋃ i, r i '' stdSimplexBoundary 2) =
      (P ×ˢ ({0, 1} : Set ℝ)) ∪ ⋃ i, ({a i} ×ˢ Icc (0 : ℝ) 1) := by
    rw [hunion, hrim', hrim', hunion, ← hAcover]
    ext x
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have htarget : (⋃ i, s i '' stdSimplexBoundary 2) =
      (P ×ˢ ({0, 1} : Set ℝ)) ∪ ⋃ i, T i := by
    rw [hunion, hsrim, hsrim, hunion, ← hAcover]
    ext x
    simp only [mem_union, mem_prod]
    tauto
  have hφV (i : Fin 2) : φ '' ({a i} ×ˢ Icc (0 : ℝ) 1) = T i := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hx' : x = (a i, x.2) := Prod.ext hx.1 rfl
      rw [hx', hφγ i x.2 hx.2]
      exact (hγ i).bijOn.mapsTo hx.2
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := (hγ i).bijOn.surjOn hy
      exact ⟨(a i, t), ⟨rfl, ht⟩, hφγ i t ht⟩
  have hφr (i : Fin 2) : φ '' (r i '' stdSimplexBoundary 2) =
      s i '' stdSimplexBoundary 2 := by
    have hv : ({a 0, a 1} ×ˢ Icc (0 : ℝ) 1) =
        ({a 0} ×ˢ Icc (0 : ℝ) 1) ∪ ({a 1} ×ˢ Icc (0 : ℝ) 1) := by
      ext x
      simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
      tauto
    rw [hrim', hsrim, hv, image_union, image_union, hφV, hφV,
      (hφfix.mono (prod_mono_left (hAP i))).image_eq, image_id]
  have hRmeet (i j : Fin 2) (hij : i ≠ j) :
      (A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1) ⊆
        r i '' stdSimplexBoundary 2 := by
    have hmeet : A i ∩ A j = {a 0, a 1} := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hAmeet
      · exact inter_comm _ _ |>.trans hAmeet
      · exact (hij rfl).elim
    rw [hrim']
    exact fun x hx => Or.inl ⟨hmeet ▸ ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  have hSmeet (i j : Fin 2) (hij : i ≠ j) :
      F i ∩ F j ⊆ s i '' stdSimplexBoundary 2 := by
    have hmeet : F i ∩ F j = T 0 ∪ T 1 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hFmeet
      · exact inter_comm _ _ |>.trans hFmeet
      · exact (hij rfl).elim
    rw [hmeet, hsrim]
    exact subset_union_left
  obtain ⟨H, hH, hHφ, hHi⟩ :=
    exists_isPLHomeomorphOn_finite_ball_union_of_boundary_maps hr hs hRmeet hSmeet
      (hsource.symm ▸ htarget.symm ▸ hφ) hφr
  have hcover : (⋃ i, A i ×ˢ Icc (0 : ℝ) 1) = P ×ˢ Icc (0 : ℝ) 1 := by
    rw [hunion, ← union_prod, hAcover]
  rw [hcover, hunion, hFcover] at hH
  rw [hsource] at hHφ
  refine ⟨H, hH, fun x hx => (hHφ (Or.inl hx)).trans (hφfix hx), ?_, hHi⟩
  intro i t ht
  have hmem : (a i, t) ∈ ⋃ i, {a i} ×ˢ Icc (0 : ℝ) 1 := mem_iUnion.mpr ⟨i, rfl, ht⟩
  exact (hHφ (Or.inr hmem)).trans (hφγ i t ht)

theorem exists_lateral_straightening_of_spanning_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {Z : (r '' stdSimplexBoundary 2) → Set (E × ℝ)}
    (hZ : ∀ z, IsPreconnected (Z z))
    (hZside : ∀ z, Z z ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
    (hZ₀ : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({0} : Set ℝ)) = {((z : E), 0)})
    (hZ₁ : ∀ z, Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) = {((z : E), 1)})
    (hdis : Pairwise fun z w => Disjoint (Z z) (Z w))
    (hcover : ⋃ z, Z z = (r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
    {x y : r '' stdSimplexBoundary 2} (hxy : x ≠ y) {α β : ℝ → E × ℝ}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (Z x))
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (Z y))
    (hα₀ : α 0 = ((x : E), 0)) (hα₁ : α 1 = ((x : E), 1))
    (hβ₀ : β 0 = ((y : E), 0)) (hβ₁ : β 1 = ((y : E), 1)) :
    ∃ H : E × ℝ → E × ℝ,
      IsPLHomeomorphOn H ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
        ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn H id ((r '' stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H ((x : E), t) = α t ∧ H ((y : E), t) = β t := by
  obtain ⟨A₀, A₁, δ₀, δ₁, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hAcover, hAmeet⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hr.isPLSphere_image_stdSimplexBoundary x.2 y.2
      (fun h => hxy (Subtype.ext h))
  obtain ⟨F₀, F₁, q₀, q₁, hq₀, hq₁, hFcover, hFmeet, hrim₀, hrim₁, -⟩ :=
    exists_complementary_lateral_disks hr zero_lt_one hZ hZside hZ₀ hZ₁ hdis hcover
      hα hβ hδ₀ hδ₁ hα₀ hα₁ hβ₀ hβ₁ hδ₀₀ hδ₀₁ hδ₁₀ hδ₁₁ hAcover hAmeet
  have hTrim (z : r '' stdSimplexBoundary 2) :
      Z z ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({0, 1} : Set ℝ)) =
        {((z : E), 0), ((z : E), 1)} := by
    rw [← singleton_union, prod_union, inter_union_distrib_left, hZ₀, hZ₁, singleton_union]
  have hrim (A : Set E) (q : (Fin 3 → ℝ) → E × ℝ)
      (hq : q '' stdSimplexBoundary 2 =
        ((Z x ∪ (A ×ˢ ({0} : Set ℝ))) ∪ Z y) ∪ (A ×ˢ ({1} : Set ℝ))) :
      q '' stdSimplexBoundary 2 = (Z x ∪ Z y) ∪ (A ×ˢ ({0, 1} : Set ℝ)) := by
    rw [hq]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨H, hH, hfix, hγ, -⟩ := exists_lateral_straightening_of_two_disk_faces
    (A := ![A₀, A₁]) (δ := ![δ₀, δ₁]) (a := ![(x : E), (y : E)])
    (T := ![Z x, Z y]) (F := ![F₀, F₁]) (γ := ![α, β]) (s := ![q₀, q₁])
    (Fin.forall_fin_two.mpr ⟨hδ₀, hδ₁⟩)
    (Fin.forall_fin_two.mpr ⟨hδ₀₀, hδ₁₀⟩)
    (Fin.forall_fin_two.mpr ⟨hδ₀₁, hδ₁₁⟩) hAcover hAmeet
    (Fin.forall_fin_two.mpr ⟨hα, hβ⟩)
    (Fin.forall_fin_two.mpr ⟨hα₀, hβ₀⟩)
    (Fin.forall_fin_two.mpr ⟨hα₁, hβ₁⟩) (hdis hxy)
    (Fin.forall_fin_two.mpr ⟨hTrim x, hTrim y⟩)
    (Fin.forall_fin_two.mpr ⟨hq₀, hq₁⟩)
    (Fin.forall_fin_two.mpr ⟨hrim A₀ q₀ hrim₀, hrim A₁ q₁ hrim₁⟩)
    hFcover hFmeet
  exact ⟨H, hH, hfix, fun t ht => ⟨hγ 0 t ht, hγ 1 t ht⟩⟩

open Classical in
theorem exists_prism_extension_fixed_caps_of_lateral_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {φ : E × ℝ → E × ℝ}
    (hφ : IsPLHomeomorphOn φ ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)
      ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn φ id ((boundaryComplex 2 D).space ×ˢ ({0, 1} : Set ℝ))) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (D.space ×ˢ Icc (0 : ℝ) 1) (D.space ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn Φ φ ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn Φ id (D.space ×ˢ ({0, 1} : Set ℝ)) := by
  classical
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  have hends : IsPolyhedron ({0, 1} : Set ℝ) := by
    rw [← singleton_union]
    exact (isHPolytope_singleton (0 : ℝ)).isPolyhedron.union
      (isHPolytope_singleton (1 : ℝ)).isPolyhedron
  have hcaps := hD.isPolyhedron.prod hends
  have hside := (isPolyhedron_space (boundaryComplex 2 D)).prod
    (show IsPolyhedron (Icc (0 : ℝ) 1) from isHPolytope_Icc.isPolyhedron)
  have heq : EqOn id φ
      ((D.space ×ˢ {0, 1}) ∩ ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)) :=
    fun x hx => (hfix ⟨hx.2.1, hx.1.2⟩).symm
  obtain ⟨b, hb, hbcap, hbside⟩ := exists_isPLHomeomorphOn_union hcaps hside
    hcaps.isPLHomeomorphOn_id hφ heq (surjOn_id _)
  have hprism := isPLBall_three_prod hD (isPLBall_Icc (zero_lt_one' ℝ))
  obtain ⟨K, hKfin, hKspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKspace.symm ▸ hprism
  have hbd := boundaryComplex_space_prism D hD (zero_lt_one' ℝ) K hKspace
  have hbb : IsPLHomeomorphOn b (boundaryComplex 3 K).space
      (boundaryComplex 3 K).space := by rw [hbd]; exact hb
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_isPLHomeomorphOn_of_boundaryComplex K K hK hK hbb
  rw [hKspace] at hΦ
  rw [hbd] at hΦb
  exact ⟨Φ, hΦ, fun x hx => (hΦb (Or.inr hx)).trans (hbside hx),
    fun x hx => (hΦb (Or.inl hx)).trans (hbcap hx)⟩

end MarkedLateralStraightening

open Classical in
theorem exists_prism_straightening_of_full_arc_family
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {γ : (boundaryComplex 2 D).space → ℝ → E × ℝ}
    (hdis : Pairwise (fun x y => Disjoint (γ x '' Icc 0 1) (γ y '' Icc 0 1)))
    (hcover : (⋃ x, γ x '' Icc 0 1) = (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)
    (hγ : ∀ x, IsPLHomeomorphOn (γ x) (Icc 0 1) (γ x '' Icc 0 1) ∧
      γ x 0 = ((x : E), 0) ∧ γ x 1 = ((x : E), 1) ∧
      γ x '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
      (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) =
        {((x : E), 0)} ∧
      (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) =
        {((x : E), 1)})
    {x y : (boundaryComplex 2 D).space} (hxy : x ≠ y) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (D.space ×ˢ Icc (0 : ℝ) 1) (D.space ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn Φ id (D.space ×ˢ ({0, 1} : Set ℝ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Φ ((x : E), t) = γ x t ∧ Φ ((y : E), t) = γ y t := by
  obtain ⟨r, hr⟩ := hD
  have hbd := hr.image_stdSimplexBoundary_eq_boundaryComplex D rfl
  have hstraight := @exists_lateral_straightening_of_spanning_family E _ _ _ D.space r hr
  rw [hbd] at hstraight
  obtain ⟨H, hH, hfix, hmap⟩ := hstraight
    (fun z => ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hγ z).1).isConnected.isPreconnected)
    (fun z => (hγ z).2.2.2.1) (fun z => (hγ z).2.2.2.2.1)
    (fun z => (hγ z).2.2.2.2.2) hdis hcover hxy (hγ x).1 (hγ y).1
    (hγ x).2.1 (hγ x).2.2.1 (hγ y).2.1 (hγ y).2.2.1
  obtain ⟨Φ, hΦ, hΦH, hΦfix⟩ :=
    exists_prism_extension_fixed_caps_of_lateral_map D ⟨r, hr⟩ hH hfix
  exact ⟨Φ, hΦ, hΦfix, fun t ht =>
    ⟨(hΦH ⟨x.2, ht⟩).trans (hmap t ht).1,
      (hΦH ⟨y.2, ht⟩).trans (hmap t ht).2⟩⟩


end DifferentialGeometry.Topology.PiecewiseLinear
