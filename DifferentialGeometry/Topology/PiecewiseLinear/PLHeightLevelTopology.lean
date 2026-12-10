/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Analysis.Convex.ConvexFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CurveHeightLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightFiberCircle
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularLevelPolygons
public import DifferentialGeometry.Topology.PlanarJordan.Innermost
public import DifferentialGeometry.Topology.PlanarJordan.RegionRecognition
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Order.LocalExtr

public section

section CurveCrossingExtremaBody

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCurveCrossingOnAt.isLocalMaxOn_surface_of_level
    {S A B U : Set E} {x : E} (hc : HasPLCurveCrossingOnAt S A B x)
    {f : E → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B) (hmax : IsLocalMaxOn f A x) :
    IsLocalMaxOn f S x := by
  obtain ⟨W, V, φ, T, P, Q, hW, hV, hxW, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ,
    hlocal⟩ := hc
  have hsmall : ∀ᶠ y in 𝓝 x, y ∈ W ∧ y ∈ U ∧
      (y ∈ S ↔ φ y ∈ T) ∧ (y ∈ A ↔ φ y ∈ P) ∧ (y ∈ B ↔ φ y ∈ Q) ∧
      (y ∈ A → f y ≤ f x) := by
    filter_upwards [hW.mem_nhds hxW, hU.mem_nhds hxU, hlocal,
      eventually_nhdsWithin_iff.mp hmax] with y hyW hyU hy hle
    exact ⟨hyW, hyU, hy.1, hy.2.1, hy.2.2, hle⟩
  obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp hsmall
  let ψ := Function.invFunOn φ W
  have h0V : (0 : E) ∈ V := hφx ▸ hφ.bijOn.mapsTo hxW
  have hψ0 : ψ 0 = x := by
    rw [← hφx]
    exact hφ.bijOn.invOn_invFunOn.1 hxW
  have hψc : ContinuousAt ψ 0 := hφ.isPiecewiseAffineOn_invFunOn.continuousOn.continuousAt
    (hV.mem_nhds h0V)
  have htarget : V ∩ ψ ⁻¹' O ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hV.mem_nhds h0V)
      (hψc.preimage_mem_nhds (hψ0.symm ▸ hO.mem_nhds hxO))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp htarget
  have hcoords : ∀ z ∈ ball (0 : E) r, φ (ψ z) = z :=
    fun z hz => hφ.bijOn.invOn_invFunOn.2 (hrsub hz).1
  have hmaps : MapsTo ψ (ball (0 : E) r ∩ (T : Set E)) (S ∩ U) := by
    intro z hz
    have ho := hOO (hrsub hz.1).2
    refine ⟨ho.2.2.1.mpr ?_, ho.2.1⟩
    rw [hcoords z hz.1]
    exact hz.2
  let g : E → ℝ := fun z => f (ψ z)
  have hg : ContinuousOn g (ball (0 : E) r ∩ (T : Set E)) :=
    hf.comp (hφ.isPiecewiseAffineOn_invFunOn.continuousOn.mono
      (fun z hz => (hrsub hz.1).1)) hmaps
  have hzero : ∀ z ∈ ball (0 : E) r ∩ (T : Set E), g z = f x ↔ z ∈ Q := by
    intro z hz
    rw [show g z = f (ψ z) from rfl, hlevel _ (hmaps hz)]
    exact (hOO (hrsub hz.1).2).2.2.2.2.1.trans (by rw [hcoords z hz.1])
  have hPne : P ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hP
    omega
  obtain ⟨v, hvP, hv0⟩ := P.ne_bot_iff.mp hPne
  have hvQ : v ∉ Q := by
    intro hvQ
    have hv : v ∈ (P ⊓ Q : Submodule ℝ E) := ⟨hvP, hvQ⟩
    rw [hPQ] at hv
    exact hv0 hv
  obtain ⟨ℓ, hℓv, hQℓ⟩ := Q.exists_le_ker_of_notMem hvQ
  have hQK : Q ≤ T ⊓ LinearMap.ker ℓ := le_inf hQT hQℓ
  have hKT : T ⊓ LinearMap.ker ℓ < T := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hv : v ∈ T ⊓ LinearMap.ker ℓ := heq.symm ▸ hPT hvP
    exact hℓv hv.2
  have hker : Q = T ⊓ LinearMap.ker ℓ := by
    apply Submodule.eq_of_le_of_finrank_eq hQK
    have hlo := Submodule.finrank_mono hQK
    have hhi := Submodule.finrank_lt_finrank_of_lt hKT
    omega
  let w := (ℓ v)⁻¹ • v
  have hwP : w ∈ P := P.smul_mem _ hvP
  have hℓw : ℓ w = 1 := by simp [w, hℓv]
  have hsc : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ ball (0 : E) r :=
    hsc.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : E) hr)
  obtain ⟨a, ha, haB⟩ := Metric.mem_nhds_iff.mp hn
  have hapos : a / 2 ∈ ball (0 : ℝ) a := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos ha)]
    linarith
  have haneg : -(a / 2) ∈ ball (0 : ℝ) a := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos ha)]
    linarith
  have hside : ∀ R : Set E, Convex ℝ R → R ⊆ ball (0 : E) r ∩ (T : Set E) →
      (∀ z ∈ R, ℓ z ≠ 0) → (∃ z ∈ R, z ∈ P) → ∀ z ∈ R, g z < f x := by
    intro R hR hRsub hRne hRP
    have hconn := hR.isPreconnected.image g (hg.mono hRsub)
    have hcover : g '' R ⊆ Iio (f x) ∪ Ioi (f x) := by
      rintro _ ⟨z, hz, rfl⟩
      have hne : g z ≠ f x := by
        intro hgz
        have hzQ := (hzero z (hRsub hz)).mp hgz
        exact hRne z hz (hQℓ hzQ)
      exact hne.lt_or_gt
    have hdis : Disjoint (Iio (f x)) (Ioi (f x)) :=
      Set.disjoint_left.mpr fun z hz hz' => lt_asymm (show z < f x from hz) hz'
    rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdis hcover with hlt | hgt
    · exact fun z hz => hlt ⟨z, hz, rfl⟩
    · obtain ⟨z, hzR, hzP⟩ := hRP
      have hzball := (hRsub hzR).1
      have ho := hOO (hrsub hzball).2
      have hzA : ψ z ∈ A := ho.2.2.2.1.mpr (by rw [hcoords z hzball]; exact hzP)
      exact ((ho.2.2.2.2.2 hzA).not_gt (hgt ⟨z, hzR, rfl⟩)).elim
  have hle : ∀ z ∈ ball (0 : E) r ∩ (T : Set E), g z ≤ f x := by
    intro z hz
    by_cases hzQ : z ∈ Q
    · exact ((hzero z hz).mpr hzQ).le
    have hℓz : ℓ z ≠ 0 := fun heq => hzQ (hker.symm ▸ ⟨hz.2, heq⟩)
    rcases hℓz.lt_or_gt with hneg | hpos
    · apply le_of_lt (hside (ball (0 : E) r ∩ (T : Set E) ∩ {y | ℓ y < 0})
        (((convex_ball (0 : E) r).inter T.convex).inter
          (convex_halfSpace_lt ℓ.isLinear 0)) inter_subset_left
        (fun y hy => hy.2.ne) ?_ z ⟨hz, hneg⟩)
      refine ⟨-(a / 2) • w, ⟨⟨haB haneg, hPT (P.smul_mem _ hwP)⟩, ?_⟩,
        P.smul_mem _ hwP⟩
      change ℓ (-(a / 2) • w) < 0
      simpa only [map_smul, smul_eq_mul, hℓw, mul_one] using neg_lt_zero.mpr (half_pos ha)
    · apply le_of_lt (hside (ball (0 : E) r ∩ (T : Set E) ∩ {y | 0 < ℓ y})
        (((convex_ball (0 : E) r).inter T.convex).inter
          (convex_halfSpace_gt ℓ.isLinear 0)) inter_subset_left
        (fun y hy => hy.2.ne') ?_ z ⟨hz, hpos⟩)
      refine ⟨(a / 2) • w, ⟨⟨haB hapos, hPT (P.smul_mem _ hwP)⟩, ?_⟩,
        P.smul_mem _ hwP⟩
      change 0 < ℓ ((a / 2) • w)
      simpa only [map_smul, smul_eq_mul, hℓw, mul_one] using half_pos ha
  apply eventually_nhdsWithin_iff.mpr
  have hφc : ContinuousAt φ x := hφ.isPiecewiseAffineOn.continuousOn.continuousAt
    (hW.mem_nhds hxW)
  have hnb : φ ⁻¹' ball (0 : E) r ∈ 𝓝 x :=
    hφc.preimage_mem_nhds (hφx.symm ▸ ball_mem_nhds (0 : E) hr)
  filter_upwards [hO.mem_nhds hxO, hnb] with y hyO hyball hyS
  have ho := hOO hyO
  have heq : ψ (φ y) = y := hφ.bijOn.invOn_invFunOn.1 ho.1
  simpa only [g, heq] using hle (φ y) ⟨hyball, ho.2.2.1.mp hyS⟩

theorem HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level
    {S A B U : Set E} {x : E} (hc : HasPLCurveCrossingOnAt S A B x)
    {f : E → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B)
    (hopen : 𝓝 (f x) ≤ Filter.map f (𝓝[S] x)) : ¬ IsLocalExtrOn f A x := by
  rintro (hmin | hmax)
  · have hneg := hc.isLocalMaxOn_surface_of_level hU hxU hf.neg
      (fun y hy => by simpa only [Pi.neg_apply, neg_inj] using hlevel y hy) hmin.neg
    have hminS : IsLocalMinOn f S x := by
      simpa only [Pi.neg_apply, neg_neg] using hneg.neg
    exact hminS.not_nhds_le_map hopen
  · exact (hc.isLocalMaxOn_surface_of_level hU hxU hf hlevel hmax).not_nhds_le_map hopen

end DifferentialGeometry.Topology.PiecewiseLinear
end CurveCrossingExtremaBody

section CurveHeightSidesBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem mem_closure_height_sides_of_notMem_vertex_image
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) (ℓ : E →ₗ[ℝ] ℝ) {r : ℝ}
    (hr : r ∉ ℓ '' K.vertices) {x : E} (hx : x ∈ K.space ∩ {y | ℓ y = r}) :
    x ∈ closure (K.space ∩ {y | ℓ y < r}) ∧
      x ∈ closure (K.space ∩ {y | r < ℓ y}) := by
  obtain ⟨a, b, -, -, hab, -, hgerm⟩ :=
    exists_edge_of_mem_fiber_of_notMem_vertex_image K hcard ℓ hr hx
  let v : E := (ℓ b - ℓ a)⁻¹ • (b - a)
  have hv : ℓ v = 1 := by
    simp only [v, map_smul, map_sub, smul_eq_mul]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm)
  let γ : ℝ → E := fun t => x + t • v
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have ht : Filter.Tendsto γ (𝓝 0) (𝓝 x) := by
    have ht0 : Filter.Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.continuousAt
    rwa [hγ0] at ht0
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ K.space := by
    filter_upwards [ht.eventually hgerm] with t htg
    apply htg.mpr
    exact ⟨t * (ℓ b - ℓ a)⁻¹, by simp only [γ, v, mul_smul]⟩
  have hxr : ℓ x = r := hx.2
  have hheight (t : ℝ) : ℓ (γ t) = r + t := by
    simp only [γ, map_add, map_smul, hv, smul_eq_mul, mul_one, hxr]
  constructor
  · have : (𝓝[Iio (0 : ℝ)] 0).NeBot := nhdsWithin_Iio_neBot le_rfl
    apply mem_closure_of_tendsto (b := 𝓝[Iio (0 : ℝ)] 0)
      (ht.mono_left nhdsWithin_le_nhds)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htm ht0
    exact ⟨htm, by change ℓ (γ t) < r; rw [hheight]; simpa using ht0⟩
  · have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    apply mem_closure_of_tendsto (b := 𝓝[Ioi (0 : ℝ)] 0)
      (ht.mono_left nhdsWithin_le_nhds)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htm ht0
    exact ⟨htm, by change r < ℓ (γ t); rw [hheight]; simpa using ht0⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CurveHeightSidesBody

section InnermostLevelBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_innermost_isPLBall {C : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hC : C.Finite) (hne : C.Nonempty) (hsphere : ∀ J ∈ C, IsPLSphere 1 J)
    (p : EuclideanSpace ℝ (Fin 2))
    (hinter : ∀ J ∈ C, ∀ T ∈ C, J ≠ T → J ∩ T ⊆ {p}) :
    ∃ J ∈ C, ∃ D : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 D ∧ frontier D = J ∧ (⋃₀ C) ∩ D = J := by
  classical
  obtain ⟨J, hJ, hinside⟩ := PlanarJordan.exists_innermost_jordan_curve_of_inter_subset_singleton
    hC.toFinset (by simpa only [Set.Finite.toFinset_nonempty] using hne)
    (fun J hJ => isJordanCurve_of_isPLSphere_one (hsphere J (hC.mem_toFinset.mp hJ))) p
    (fun J hJ T hT hJT => hinter J (hC.mem_toFinset.mp hJ) T (hC.mem_toFinset.mp hT) hJT)
  have hJC : J ∈ C := hC.mem_toFinset.mp hJ
  have hJsep := Schoenflies.jordan_curve_theorem (isJordanCurve_of_isPLSphere_one (hsphere J hJC))
  let D := closure (Schoenflies.inside J)
  have hD : IsPLBall 2 D := isPLBall_closure_inside_of_isPLSphere_one (hsphere J hJC)
  have hfront : frontier D = J := frontier_closure_inside_of_isPLSphere_one (hsphere J hJC)
  have hDunion : D = Schoenflies.inside J ∪ J := by
    dsimp only [D]
    rw [closure_eq_self_union_frontier, hJsep.frontier_inside]
  refine ⟨J, hJC, D, hD, hfront, ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, hxD⟩
    rcases hDunion.subset hxD with hxinside | hxJ
    · obtain ⟨T, hT, hxT⟩ := mem_sUnion.mp hxC
      exact (Set.disjoint_left.mp (hinside T (hC.mem_toFinset.mpr hT)) hxinside hxT).elim
    · exact hxJ
  · intro hxJ
    exact ⟨mem_sUnion.mpr ⟨J, hJC, hxJ⟩, hDunion.symm.subset (Or.inr hxJ)⟩

theorem exists_spanning_disk_of_mem_heightSingularPoints {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (D : Set E) (f : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      (f '' stdSimplexBoundary 2) ∈ levelPolygons K.space ℓ (ℓ p) ∧
      K.space ∩ D = f '' stdSimplexBoundary 2 ∧ D ⊆ W ∩ {x | ℓ x = ℓ p} ∧
      D ∉ 𝓝[{x | ℓ x = ℓ p}] p := by
  classical
  let C := levelPolygons K.space ℓ (ℓ p)
  let F := {x | ℓ x = ℓ p}
  have hCfin : C.Finite :=
    finite_levelPolygons K (fun s hs => hK.card_le K hs) hdimE ℓ hℓ hinj (ℓ p)
  have hpC : p ∈ ⋃₀ C := mem_sUnion_levelPolygons_of_mem_heightSingularPoints K hK hdimE ℓ hℓ hinj
      hp
  have hCne : C.Nonempty := by
    obtain ⟨J, hJ, -⟩ := mem_sUnion.mp hpC
    exact ⟨J, hJ⟩
  have hpv := heightSingularPoints_subset_vertices K hK.isCombinatorialManifoldWithBoundary hdimE ℓ
      hℓ hinj hp
  have hcover : K.space ∩ F = ⋃₀ C := by
    rw [show F = {x | ℓ x = ℓ p} from rfl,
      fiber_eq_singleton_union_sUnion_levelPolygons K hK hdimE ℓ hℓ hinj hpv,
      union_eq_right.mpr (singleton_subset_iff.mpr hpC)]
  obtain ⟨e, π, hleft, hfixed, heheight⟩ := exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ (ℓ
      p)
  have hπinj : InjOn π F := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr hx).symm.trans ((congrArg e hxy).trans ((hfixed y).mpr hy))
  have hπJ : ∀ J ∈ C, IsPLHomeomorphOn π J (π '' J) := by
    intro J hJ
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.1.isPolyhedron
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJ.1.isPolyhedron (subset_univ _))
      ⟨mapsTo_image _ _, hπinj.mono (hJ.2.trans inter_subset_right), fun _ h => h⟩
  have heπJ : ∀ J ∈ C, e '' (π '' J) = J := by
    intro J hJ
    rw [image_image]
    have heq : EqOn (e ∘ π) id J := fun x hx => (hfixed x).mpr (hJ.2 hx).2
    exact heq.image_eq.trans (image_id _)
  let C' := (fun J => π '' J) '' C
  have hC'fin : C'.Finite := hCfin.image _
  have hC'ne : C'.Nonempty := hCne.image _
  have hC'sphere : ∀ J ∈ C', IsPLSphere 1 J := by
    rintro J ⟨A, hA, rfl⟩
    exact hA.1.of_isPLHomeomorphOn (hπJ A hA)
  have hC'inter : ∀ J ∈ C', ∀ T ∈ C', J ≠ T → J ∩ T ⊆ {π p} := by
    rintro J ⟨A, hA, rfl⟩ T ⟨B, hB, rfl⟩ hne x ⟨⟨a, ha, hax⟩, b, hb, hbx⟩
    have hab : a = b := hπinj (hA.2 ha).2 (hB.2 hb).2 (hax.trans hbx.symm)
    have hAB : A ≠ B := fun h => hne (congrArg (fun J => π '' J) h)
    have hap : a = p := inter_subset_singleton_levelPolygons_of_ne K hK hdimE ℓ hℓ hinj hpv
      hA hB hAB ⟨ha, hab.symm ▸ hb⟩
    exact hax.symm.trans (congrArg π hap)
  obtain ⟨J', hJ', A, hA, hAfr, hAinter⟩ :=
    exists_innermost_isPLBall hC'fin hC'ne hC'sphere (π p) hC'inter
  obtain ⟨J, hJ, rfl⟩ := hJ'
  have heA : IsPLHomeomorphOn e A (e '' A) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hA.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron hA.isPolyhedron
          (subset_univ _))
      ⟨mapsTo_image _ _, hleft.injective.injOn, fun _ h => h⟩
  have hπcover : π '' (K.space ∩ F) = ⋃₀ C' := by
    rw [hcover, image_sUnion]
  have hJA : π '' J ⊆ A :=
    hAfr.symm.subset.trans (frontier_subset_closure.trans
        hA.isPolyhedron.isClosed.closure_eq.subset)
  have hSD : K.space ∩ (e '' A) = J := by
    apply Subset.antisymm
    · rintro x ⟨hxK, y, hyA, rfl⟩
      have hyC : y ∈ ⋃₀ C' := by
        rw [← hπcover]
        exact ⟨e y, ⟨hxK, heheight y⟩, hleft y⟩
      have hyJ : y ∈ π '' J := hAinter.subset ⟨hyC, hyA⟩
      exact (heπJ J hJ).subset (mem_image_of_mem e hyJ)
    · intro x hxJ
      exact ⟨(hJ.2 hxJ).1, π x, hJA (mem_image_of_mem π hxJ), (hfixed x).mpr (hJ.2 hxJ).2⟩
  have hecont : Continuous e :=
    continuousOn_univ.mp (isPiecewiseAffineOn_of_affine e isOpen_univ).continuousOn
  have hJW : π '' J ⊆ e ⁻¹' W := by
    rintro y ⟨x, hxJ, rfl⟩
    change e (π x) ∈ W
    rw [(hfixed x).mpr (hJ.2 hxJ).2]
    exact hKW (hJ.2 hxJ).1
  have hAW : A ⊆ e ⁻¹' W := Analysis.Convex.subset_of_isCompact_of_frontier_subset_open_convex
    hA.isPolyhedron.isCompact (hW.preimage hecont) (hWconv.affine_preimage e)
    ((hJ.1.nonempty.image π).mono hJW) (hAfr.trans_le hJW)
  have hepp : e (π p) = p := (hfixed p).mpr rfl
  have hpnot : π p ∉ interior A := by
    intro hpA
    have hpJ : p ∈ J := hSD.subset ⟨hp.1, π p, interior_subset hpA, hepp⟩
    have hpfr : π p ∈ frontier A := hAfr.symm.subset (mem_image_of_mem π hpJ)
    exact hpfr.2 hpA
  obtain ⟨u, hu⟩ := hA
  have hboundary : (e ∘ u) '' stdSimplexBoundary 2 = J := by
    rw [image_comp, IsPLHomeomorphOn.image_stdSimplexBoundary hu, hAfr, heπJ J hJ]
  refine ⟨e '' A, e ∘ u, hu.trans heA, hboundary.symm ▸ hJ, ?_, ?_, ?_⟩
  · exact hSD.trans hboundary.symm
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨hAW hy, heheight y⟩
  · intro hDnhds
    have het : Filter.Tendsto e (𝓝 (π p)) (𝓝[F] p) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [hepp] using (hecont.continuousAt (x := π p)).tendsto,
        Filter.Eventually.of_forall heheight⟩
    have hAnhds := het hDnhds
    change e ⁻¹' (e '' A) ∈ 𝓝 (π p) at hAnhds
    rw [hleft.injective.preimage_image] at hAnhds
    exact hpnot (mem_interior_iff_mem_nhds.mpr hAnhds)

end DifferentialGeometry.Topology.PiecewiseLinear
end InnermostLevelBody

section FiberFillingBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_closure_inter_fiber
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (hdim : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hJ : IsPLSphere 1 (frontier U ∩ {x | ℓ x = r}))
    (hne : (U ∩ {x | ℓ x = r}).Nonempty) :
    ∃ f : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (closure U ∩ {x | ℓ x = r}) ∧
      f '' stdSimplexBoundary 2 = frontier U ∩ {x | ℓ x = r} := by
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber hdim ℓ hℓ r
  let J := frontier U ∩ {x | ℓ x = r}
  let W := e ⁻¹' U
  have hπinj : InjOn π J := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr hx.2).symm.trans ((congrArg e hxy).trans ((hfixed y).mpr hy.2))
  have hπ : IsPLHomeomorphOn π J (π '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _)) hπinj.bijOn_image
  have hJ' : IsPLSphere 1 (π '' J) := hJ.of_isPLHomeomorphOn hπ
  have hpreJ : e ⁻¹' frontier U = π '' J := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, ⟨hy, hheight y⟩, hleft y⟩
    · rintro ⟨x, hx, rfl⟩
      change e (π x) ∈ frontier U
      rw [(hfixed x).mpr hx.2]
      exact hx.1
  have hWopen : IsOpen W := hU.preimage e.continuous_of_finiteDimensional
  have hWbounded : Bornology.IsBounded W :=
    ((LinearMap.toContinuousLinearMap π).lipschitzWith.isBounded_image hbounded).subset
      (fun y hy => ⟨e y, hy, hleft y⟩)
  have hWne : W.Nonempty := by
    obtain ⟨x, hxU, hxr⟩ := hne
    refine ⟨π x, ?_⟩
    change e (π x) ∈ U
    rwa [(hfixed x).mpr hxr]
  have hWfront : frontier W ⊆ π '' J :=
    (e.continuous_of_finiteDimensional.frontier_preimage_subset U).trans_eq hpreJ
  have hWdis : Disjoint W (π '' J) := by
    rw [← hpreJ]
    exact (show Disjoint U (frontier U) from
      disjoint_interior_frontier.mono_left hU.interior_eq.symm.subset).preimage e
  have hW : W = Schoenflies.inside (π '' J) :=
    PlanarJordan.eq_inside_of_isOpen_isBounded_frontier_subset
      (isJordanCurve_of_isPLSphere_one hJ') hWopen hWbounded hWne hWfront hWdis
  have hA : IsPLBall 2 (closure W) := by
    rw [hW]
    exact isPLBall_closure_inside_of_isPLSphere_one hJ'
  have hfront : frontier (closure W) = π '' J := by
    rw [hW]
    exact frontier_closure_inside_of_isPLSphere_one hJ'
  have hpre : e ⁻¹' closure U = closure W := by
    rw [closure_eq_self_union_frontier U, preimage_union, hpreJ]
    change W ∪ π '' J = closure W
    rw [hW, closure_eq_self_union_frontier]
    exact congrArg (fun A => Schoenflies.inside (π '' J) ∪ A)
      (Schoenflies.jordan_curve_theorem (isJordanCurve_of_isPLSphere_one hJ')).frontier_inside.symm
  have himage : e '' closure W = closure U ∩ {x | ℓ x = r} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hpre.symm.subset hy, hheight y⟩
    · rintro ⟨hx, hxr⟩
      refine ⟨π x, hpre.subset ?_, (hfixed x).mpr hxr⟩
      change e (π x) ∈ closure U
      rwa [(hfixed x).mpr hxr]
  have he : IsPLHomeomorphOn e (closure W) (closure U ∩ {x | ℓ x = r}) := by
    rw [← himage]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hA.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron
        hA.isPolyhedron (subset_univ _)) hleft.injective.injOn.bijOn_image
  have heπJ : e '' (π '' J) = J := by
    rw [image_image]
    have heq : EqOn (e ∘ π) id J := fun x hx => (hfixed x).mpr hx.2
    exact heq.image_eq.trans (image_id _)
  obtain ⟨g, hg⟩ := hA
  refine ⟨e ∘ g, hg.trans he, ?_⟩
  rw [image_comp, hg.image_stdSimplexBoundary, hfront, heπJ]

theorem exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero
    (L R : Geometry.SimplicialComplex ℝ E) [Finite L.faces] [Finite R.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (hRfront : frontier R.space = L.space) (hRcl : closure (interior R.space) = R.space)
    (hRconn : IsPreconnected (interior R.space))
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    (hzero : heightIndex L.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ x ∈ L.space, ℓ x < r) (habove : ∃ y ∈ L.space, r < ℓ y) :
    ∃ f : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (R.space ∩ {x | ℓ x = r}) ∧
      f '' stdSimplexBoundary 2 = L.space ∩ {x | ℓ x = r} := by
  have hUfront : frontier (interior R.space) = L.space := by
    rw [frontier, hRcl, interior_interior, ← (isPolyhedron_space R).isClosed.frontier_eq, hRfront]
  have hJ : IsPLSphere 1 (frontier (interior R.space) ∩ {x | ℓ x = r}) := by
    rw [hUfront]
    exact isPLSphere_one_fiber_of_heightIndex_eq_zero L hL hdim ℓ hℓ hinj hzero r hbelow habove
  have hne : (interior R.space ∩ {x | ℓ x = r}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := hbelow
    obtain ⟨y, hy, hry⟩ := habove
    have hxcl : x ∈ closure (interior R.space) :=
      frontier_subset_closure (hUfront.symm.subset hx)
    have hycl : y ∈ closure (interior R.space) :=
      frontier_subset_closure (hUfront.symm.subset hy)
    obtain ⟨a, har, ha⟩ := mem_closure_iff.mp hxcl {z | ℓ z < r}
      (isOpen_lt ℓ.continuous continuous_const) hxr
    obtain ⟨b, hrb, hb⟩ := mem_closure_iff.mp hycl {z | r < ℓ z}
      (isOpen_lt continuous_const ℓ.continuous) hry
    obtain ⟨z, hz, hzr⟩ := hRconn.intermediate_value ha hb
      ℓ.continuous.continuousOn ⟨har.le, hrb.le⟩
    exact ⟨z, hz, hzr⟩
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hz
  obtain ⟨f, hf, hfJ⟩ := exists_isPLHomeomorphOn_closure_inter_fiber isOpen_interior
    ((isPolyhedron_space R).isCompact.isBounded.subset interior_subset) hdim ℓ.toLinearMap hlinear
        hJ hne
  exact ⟨f, hRcl ▸ hf, hUfront ▸ hfJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end FiberFillingBody

section MeridianBigonStripBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_upper_returning_arc_in_strip
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P B : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P) (hBP : B ⊆ P)
    (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {β : ℝ → F} (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1))
    (hβside : β '' Icc 0 1 ⊆ f '' (B ×ˢ Icc 0 1)) {g : F → ℝ}
    (hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ht : β t ∈ S,
      (e ⟨β t, ht⟩).2 = (g (β t) : loopCircle))
    {m : ℤ} (hzero : g (β 0) = m) (hone : g (β 1) = m)
    (hopen : ∀ t ∈ Ioo (0 : ℝ) 1, g (β t) < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) - δ ≤ g (β t) ∧ g (β t) ≤ m) :
    ∃ (a : ℝ) (γ : ℝ → E × ℝ), 0 < a ∧ a < 1 ∧
      IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ '' Icc 0 1 ⊆ B ×ˢ Ioc a 1 ∧
      (γ '' Icc 0 1) ∩ (B ×ˢ ({1} : Set ℝ)) = {γ 0, γ 1} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = β t) ∧
      f '' (γ '' Icc 0 1) = β '' Icc 0 1 := by
  classical
  let a : ℝ := (1 - δ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hgap : a < 1 - δ := by dsimp [a]; linarith
  have hstrip := hf.isPLHomeomorphOn_strip hP ha.le le_rfl (Or.inl ha)
  have hβstrip : β '' Icc 0 1 ⊆ f '' (P ×ˢ Icc a 1) := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨⟨x, u⟩, ⟨hxB, hu⟩, hxu⟩ := hβside ⟨t, ht, rfl⟩
    have hys : β t ∈ S := hf.image_eq ▸ ⟨(x, u), ⟨hBP hxB, hu⟩, hxu⟩
    let v : ℝ := g (β t) - m + 1
    have hv : v ∈ Icc a 1 := by
      obtain ⟨hl, hu⟩ := hbound t ht
      dsimp [v]
      exact ⟨by linarith, by linarith⟩
    have hm : ((m : ℝ) : loopCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨m, by simp only [zsmul_eq_mul, mul_one]⟩
    have hvcoe : (v : loopCircle) = (g (β t) : loopCircle) := by
      change ((g (β t) - (m : ℝ) + 1 : ℝ) : loopCircle) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub, hm, AddCircle.coe_period, sub_zero, add_zero]
    have hxu' : e.symm (⟨x, hBP hxB⟩, (u : loopCircle)) = (⟨β t, hys⟩ : S) := by
      apply Subtype.ext
      exact (he ⟨x, hBP hxB⟩ ⟨u, hu⟩).trans hxu
    have hucoe : (u : loopCircle) = (g (β t) : loopCircle) := by
      rw [← hlift t ht hys, ← hxu', e.apply_symm_apply]
    have hxv := he ⟨x, hBP hxB⟩ ⟨v, ha.le.trans hv.1, hv.2⟩
    change (e.symm (⟨x, hBP hxB⟩, (v : loopCircle)) : F) = f (x, v) at hxv
    rw [hvcoe, ← hucoe, hxu'] at hxv
    exact ⟨(x, v), ⟨hBP hxB, hv⟩, hxv.symm⟩
  let γ : ℝ → E × ℝ := Function.invFunOn f (P ×ˢ Icc a 1) ∘ β
  have hγ := hβ.trans (hstrip.symm.restrict
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβ).isPolyhedron hβstrip)
  have hγimage : Function.invFunOn f (P ×ˢ Icc a 1) '' (β '' Icc 0 1) =
      γ '' Icc 0 1 := image_image _ _ _
  rw [hγimage] at hγ
  have hγmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (γ t) = β t :=
    hstrip.bijOn.invOn_invFunOn.2 (hβstrip ⟨t, ht, rfl⟩)
  have hγcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ t).1 ∈ B ∧ (γ t).2 = g (β t) - m + 1 := by
    obtain ⟨⟨x, u⟩, ⟨hxB, hu⟩, hxu⟩ := hβside ⟨t, ht, rfl⟩
    have hγP := hstrip.symm.bijOn.mapsTo (hβstrip ⟨t, ht, rfl⟩)
    have hys : β t ∈ S := hf.image_eq ▸ ⟨(x, u), ⟨hBP hxB, hu⟩, hxu⟩
    have hγe := he ⟨(γ t).1, hγP.1⟩
      ⟨(γ t).2, ha.le.trans hγP.2.1, hγP.2.2⟩
    have hxe := he ⟨x, hBP hxB⟩ ⟨u, hu⟩
    have hex : (e ⟨β t, hys⟩).1 = ⟨x, hBP hxB⟩ := by
      have hh : e.symm (⟨x, hBP hxB⟩, (u : loopCircle)) = (⟨β t, hys⟩ : S) :=
        Subtype.ext (hxe.trans hxu)
      rw [← hh, e.apply_symm_apply]
    have heγ : e.symm (⟨(γ t).1, hγP.1⟩, ((γ t).2 : loopCircle)) =
        (⟨β t, hys⟩ : S) := Subtype.ext (hγe.trans (hγmap t ht))
    have hfst : (γ t).1 = x := by
      rw [← heγ, e.apply_symm_apply] at hex
      exact congrArg Subtype.val hex
    refine ⟨hfst ▸ hxB, ?_⟩
    have hcoe : ((γ t).2 : loopCircle) = (g (β t) : loopCircle) := by
      rw [← hlift t ht hys, ← heγ, e.apply_symm_apply]
    have hm : ((m : ℝ) : loopCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨m, by simp only [zsmul_eq_mul, mul_one]⟩
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (p := (1 : ℝ)) (a := 0) ⟨ha.trans_le hγP.2.1, by simpa using hγP.2.2⟩
      (show g (β t) - m + 1 ∈ Ioc (0 : ℝ) (0 + 1) from by
        obtain ⟨hl, hu⟩ := hbound t ht
        constructor <;> linarith)).mp
    rw [AddCircle.coe_add, AddCircle.coe_sub, hm, AddCircle.coe_period,
      sub_zero, add_zero]
    exact hcoe
  have hγside : γ '' Icc 0 1 ⊆ B ×ˢ Ioc a 1 := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨hB, hheight⟩ := hγcoord t ht
    obtain ⟨hl, hu⟩ := hbound t ht
    exact ⟨hB, by rw [hheight]; linarith, by rw [hheight]; linarith⟩
  refine ⟨a, γ, ha, ha1, hγ, hγside, ?_, hγmap, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, -, htop⟩
      rcases ht.1.eq_or_lt with ht0 | ht0
      · exact Or.inl (congrArg γ ht0.symm)
      · rcases ht.2.eq_or_lt with ht1 | ht1
        · exact Or.inr (congrArg γ ht1)
        · have hc := (hγcoord t ht).2
          have ho := hopen t ⟨ht0, ht1⟩
          have : (γ t).2 = 1 := htop
          linarith
    · rintro (rfl | rfl)
      · refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
          (hγcoord 0 ⟨le_rfl, zero_le_one⟩).1, ?_⟩
        rw [(hγcoord 0 ⟨le_rfl, zero_le_one⟩).2, hzero, sub_self, zero_add]
        rfl
      · refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
          (hγcoord 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
        rw [(hγcoord 1 ⟨zero_le_one, le_rfl⟩).2, hone, sub_self, zero_add]
        rfl
  · rw [image_image]
    exact image_congr fun t ht => hγmap t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end MeridianBigonStripBody
