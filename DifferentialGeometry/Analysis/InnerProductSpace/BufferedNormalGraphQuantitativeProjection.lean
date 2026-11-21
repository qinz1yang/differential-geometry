module

public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraphProjection
public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraphValue
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphMapDerivative
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphStationarity
public import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalErrorCoordinates
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionSurjectivity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis

section
variable {E F Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem norm_fderiv_variable_normal_graph_remainder_le
    (g : E → F) (u : Z → E) (v : Z → F) (x : Z)
    (hg : DifferentiableAt ℝ g (u x))
    (hdg : DifferentiableAt ℝ (fderiv ℝ g) (u x))
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun z => (ContinuousLinearMap.adjoint (fderiv ℝ g (u z)))
      (g (u z)-v z)) x‖ ≤
      ‖fderiv ℝ g (u x)‖ *
        (‖fderiv ℝ g (u x)‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖) +
      ‖fderiv ℝ (fderiv ℝ g) (u x)‖ * ‖fderiv ℝ u x‖ * ‖g (u x)-v x‖ := by
  let J : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hJnorm (A : E →L[ℝ] F) : ‖J A‖ = ‖A‖ :=
    ContinuousLinearMap.adjoint.norm_map A
  have hc := (J.hasFDerivAt.comp x (hdg.hasFDerivAt.comp x hu.hasFDerivAt)).clm_apply
    ((hg.hasFDerivAt.comp x hu.hasFDerivAt).sub hv.hasFDerivAt)
  change ‖fderiv ℝ (fun z =>
    (((J : (E →L[ℝ] F) → F →L[ℝ] E) ∘ (fderiv ℝ g ∘ u)) z)
      ((g ∘ u - v) z)) x‖ ≤ _
  rw [hc.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖J (fderiv ℝ g (u x))
      ((fderiv ℝ g (u x)) ((fderiv ℝ u x) w)-(fderiv ℝ v x) w) +
    J ((fderiv ℝ (fderiv ℝ g) (u x)) ((fderiv ℝ u x) w)) (g (u x)-v x)‖ ≤ _
  have huapply := (fderiv ℝ u x).le_opNorm w
  have hres : ‖(fderiv ℝ g (u x)) ((fderiv ℝ u x) w)-(fderiv ℝ v x) w‖ ≤
      (‖fderiv ℝ g (u x)‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖)*‖w‖ := by
    calc
      _ ≤ ‖(fderiv ℝ g (u x)) ((fderiv ℝ u x) w)‖ + ‖(fderiv ℝ v x) w‖ := norm_sub_le _ _
      _ ≤ ‖fderiv ℝ g (u x)‖ * (‖fderiv ℝ u x‖ * ‖w‖) + ‖fderiv ℝ v x‖ * ‖w‖ := by
        apply add_le_add _ ((fderiv ℝ v x).le_opNorm w)
        exact ((fderiv ℝ g (u x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left huapply (norm_nonneg _))
      _ = _ := by ring
  have hfirst : ‖J (fderiv ℝ g (u x))
      ((fderiv ℝ g (u x)) ((fderiv ℝ u x) w)-(fderiv ℝ v x) w)‖ ≤
      (‖fderiv ℝ g (u x)‖ *
        (‖fderiv ℝ g (u x)‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖))*‖w‖ := by
    calc
      _ ≤ ‖J (fderiv ℝ g (u x))‖ *
          ‖(fderiv ℝ g (u x)) ((fderiv ℝ u x) w)-(fderiv ℝ v x) w‖ :=
        (J (fderiv ℝ g (u x))).le_opNorm _
      _ ≤ ‖fderiv ℝ g (u x)‖ *
          ((‖fderiv ℝ g (u x)‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖)*‖w‖) := by
        rw [hJnorm]
        exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)
      _ = _ := by ring
  have hsecond : ‖J ((fderiv ℝ (fderiv ℝ g) (u x)) ((fderiv ℝ u x) w)) (g (u x)-v x)‖ ≤
      (‖fderiv ℝ (fderiv ℝ g) (u x)‖ * ‖fderiv ℝ u x‖ * ‖g (u x)-v x‖)*‖w‖ := by
    calc
      _ ≤ ‖J ((fderiv ℝ (fderiv ℝ g) (u x)) ((fderiv ℝ u x) w))‖ * ‖g (u x)-v x‖ :=
        (J ((fderiv ℝ (fderiv ℝ g) (u x)) ((fderiv ℝ u x) w))).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (u x)‖ * (‖fderiv ℝ u x‖ * ‖w‖))*‖g (u x)-v x‖ := by
        rw [hJnorm]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact ((fderiv ℝ (fderiv ℝ g) (u x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left huapply (norm_nonneg _))
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_fderiv_tangent_map_sub_projection_le_of_normal_equation
    (L : Submodule ℝ H) [CompleteSpace L] [CompleteSpace Lᗮ]
    (o : H) (g : L → Lᗮ) (T : H → L) (z : H) (R a : ℝ)
    (hR : 0 < R) (ha : a ≤ 1 / 100)
    (hT : DifferentiableAt ℝ T z) (hg : DifferentiableAt ℝ g (T z))
    (hdg : DifferentiableAt ℝ (fderiv ℝ g) (T z))
    (hvalue : ‖g (T z)‖ ≤ a * R) (hfirst : ‖fderiv ℝ g (T z)‖ ≤ a)
    (hsecond : ‖fderiv ℝ (fderiv ℝ g) (T z)‖ ≤ a / R)
    (hvnorm : ‖Lᗮ.orthogonalProjectionOnto (z - o)‖ ≤ R)
    (hequation : ∀ᶠ y in 𝓝 z,
      T y - L.orthogonalProjectionOnto (y - o) +
        (ContinuousLinearMap.adjoint (fderiv ℝ g (T y)))
          (g (T y) - Lᗮ.orthogonalProjectionOnto (y - o)) = 0) :
    ‖fderiv ℝ T z - L.orthogonalProjectionOnto‖ ≤ 5 * a := by
  let u : H → L := fun y => L.orthogonalProjectionOnto (y-o)
  let v : H → Lᗮ := fun y => Lᗮ.orthogonalProjectionOnto (y-o)
  let e : H → L := fun y => (ContinuousLinearMap.adjoint (fderiv ℝ g (T y)))
    (g (T y)-v y)
  let J : (L →L[ℝ] Lᗮ) →L[ℝ] (Lᗮ →L[ℝ] L) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : HasFDerivAt u L.orthogonalProjectionOnto z := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using
      L.orthogonalProjectionOnto.hasFDerivAt.comp (f := fun y : H => y-o) z
        ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const o)
  have hv : HasFDerivAt v Lᗮ.orthogonalProjectionOnto z := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using
      Lᗮ.orthogonalProjectionOnto.hasFDerivAt.comp (f := fun y : H => y-o) z
        ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const o)
  have he : DifferentiableAt ℝ e z :=
    (J.differentiableAt.comp z (hdg.comp z hT)).clm_apply
      ((hg.comp z hT).sub hv.differentiableAt)
  have heq : (fun y => T y-u y) =ᶠ[𝓝 z] (fun y => -e y) := by
    filter_upwards [hequation] with y hy
    exact eq_neg_of_add_eq_zero_left hy
  have hderiv : fderiv ℝ T z-L.orthogonalProjectionOnto = -fderiv ℝ e z := by
    have hh := heq.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (T - u) z = fderiv ℝ (-e) z at hh
    rwa [(hT.hasFDerivAt.sub hu).fderiv,he.hasFDerivAt.neg.fderiv] at hh
  have hnorm : ‖fderiv ℝ T z-L.orthogonalProjectionOnto‖ = ‖fderiv ℝ e z‖ := by
    rw [hderiv,norm_neg]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hfirst
  have hres : ‖g (T z)-v z‖ ≤ (a+1)*R := by
    have hh := (norm_sub_le (g (T z)) (v z)).trans (add_le_add hvalue hvnorm)
    nlinarith
  have hvar := norm_fderiv_variable_normal_graph_remainder_le g T v z hg hdg hT hv.differentiableAt
  rw [hv.fderiv] at hvar
  have hvop : ‖Lᗮ.orthogonalProjectionOnto‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [one_mul] using Lᗮ.norm_orthogonalProjectionOnto_apply_le w
  have hscaled : ‖fderiv ℝ e z‖ ≤ a+(a+2*a^2)*‖fderiv ℝ T z‖ := by
    apply hvar.trans
    calc
      _ ≤ a*(a*‖fderiv ℝ T z‖+1)+(a/R)*‖fderiv ℝ T z‖*((a+1)*R) := by
        gcongr
      _ = _ := by field_simp [hR.ne']; ring
  let c : ℝ := ‖fderiv ℝ T z-L.orthogonalProjectionOnto‖
  let q : ℝ := a+2*a^2
  have hc0 : 0 ≤ c := norm_nonneg _
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hDT : ‖fderiv ℝ T z‖ ≤ 1+c := by
    have hh := norm_add_le (fderiv ℝ T z-L.orthogonalProjectionOnto) L.orthogonalProjectionOnto
    have hp : ‖L.orthogonalProjectionOnto‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simpa only [one_mul] using L.norm_orthogonalProjectionOnto_apply_le w
    rw [sub_add_cancel] at hh
    dsimp [c]
    linarith
  have habsorb : c ≤ a+q*(1+c) := by
    change ‖fderiv ℝ T z-L.orthogonalProjectionOnto‖ ≤ _
    rw [hnorm]
    exact hscaled.trans (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hDT hq0))
  have haa : a*a ≤ a/100 := by nlinarith [mul_le_mul_of_nonneg_left ha ha0]
  have hqhalf : q ≤ 1/2 := by dsimp [q]; nlinarith
  have hqc : q*c ≤ c/2 := by nlinarith [mul_le_mul_of_nonneg_right hqhalf hc0]
  have hc : c ≤ 2*(a+q) := by nlinarith
  change c ≤ 5*a
  dsimp [q] at hc
  nlinarith
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_fderiv_nearest_map_sub_starProjection_le
    (L : Submodule ℝ H) [CompleteSpace L] [CompleteSpace Lᗮ]
    (o : H) (g : L → Lᗮ) (W : Set H) (P : H → H) (R a : ℝ)
    (hR : 0 < R) (ha : a ≤ 1 / 100)
    (hg : ContDiffOn ℝ 2 g (ball 0 (4 * R)))
    (hvalue : ∀ t ∈ ball (0 : L) (4 * R), ‖g t‖ ≤ a * R)
    (hfirst : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ g t‖ ≤ a)
    (hsecond : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R)
    (hgraph : ∀ t ∈ ball (0 : L) (4 * R),
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hsheet : ∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
      y = o + orthogonalCoordinateSum L (t, g t))
    (hnearest : ∀ y ∈ ball o R, P y ∈ W ∧ IsMinOn (fun w => dist y w) W (P y))
    (z : H) (hz : z ∈ ball o R) (hP : DifferentiableAt ℝ P z) :
    ‖fderiv ℝ P z - L.starProjection‖ ≤ 7 * a := by
  let T : H → L := fun y => L.orthogonalProjectionOnto (P y-o)
  let u : H → L := fun y => L.orthogonalProjectionOnto (y-o)
  let v : H → Lᗮ := fun y => Lᗮ.orthogonalProjectionOnto (y-o)
  have hrepresentation (y : H) (hy : y ∈ ball o R) :
      T y ∈ ball (0 : L) (4*R) ∧ P y=o+orthogonalCoordinateSum L (T y,g (T y)) := by
    obtain ⟨_,_,t,ht,heq⟩ := minimizer_mem_buffered_normal_graph L o g W R a hR ha
      hvalue hgraph hsheet y (P y) hy (hnearest y hy).1 (hnearest y hy).2
    have htT : T y=t := by
      have hsub : P y-o=(t : H)+(g t : H) := by
        rw [heq]
        change (o+((t : H)+(g t : H)))-o=_
        abel
      change L.orthogonalProjectionOnto (P y-o)=t
      rw [hsub,map_add,L.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g t).property,add_zero]
    have ht4 : t ∈ ball (0 : L) (4*R) := by
      have hh : dist t 0 < 5*R/2 := ht
      change dist t 0 < 4*R
      linarith
    exact ⟨htT.symm ▸ ht4, by simpa only [htT] using heq⟩
  have hdg : ContDiffOn ℝ 1 (fderiv ℝ g) (ball (0 : L) (4*R)) :=
    hg.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hdiff (t : L) (ht : t ∈ ball (0 : L) (4*R)) :
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (fderiv ℝ g) t := by
    exact ⟨(hg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num),
      (hdg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)⟩
  have hstation (y : H) (hy : y ∈ ball o R) :
      T y-u y+(ContinuousLinearMap.adjoint (fderiv ℝ g (T y))) (g (T y)-v y)=0 := by
    have hsplit : o+orthogonalCoordinateSum L (u y,v y)=y := by
      change o+(L.starProjection (y-o)+Lᗮ.starProjection (y-o))=y
      rw [L.starProjection_add_starProjection_orthogonal]
      abel
    have hmin : IsMinOn (fun w => dist (o+orthogonalCoordinateSum L (u y,v y)) w)
        W (o+orthogonalCoordinateSum L (T y,g (T y))) := by
      rw [hsplit,← (hrepresentation y hy).2]
      exact (hnearest y hy).2
    exact normal_equation_of_isMinOn_normal_graph L o g (ball 0 (4*R)) W
      (u y) (T y) (v y) (isOpen_ball.mem_nhds (hrepresentation y hy).1)
      (hdiff _ (hrepresentation y hy).1).1 hgraph hmin
  have hT : DifferentiableAt ℝ T z :=
    L.orthogonalProjectionOnto.differentiableAt.comp z (hP.sub_const o)
  have ht := (hrepresentation z hz).1
  have hvnorm : ‖Lᗮ.orthogonalProjectionOnto (z-o)‖ ≤ R :=
    (Lᗮ.norm_orthogonalProjectionOnto_apply_le (z-o)).trans
      (by simpa only [dist_eq_norm] using (show dist z o < R from hz).le)
  have hevent : ∀ᶠ y in 𝓝 z,
      T y-L.orthogonalProjectionOnto (y-o)+
        (ContinuousLinearMap.adjoint (fderiv ℝ g (T y)))
          (g (T y)-Lᗮ.orthogonalProjectionOnto (y-o))=0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact hstation y hy
  have htan := norm_fderiv_tangent_map_sub_projection_le_of_normal_equation L o g T z R a
    hR ha hT (hdiff _ ht).1 (hdiff _ ht).2 (hvalue _ ht) (hfirst _ ht)
    (hsecond _ ht) hvnorm hevent
  have hPeq : P =ᶠ[𝓝 z] (fun y => o+orthogonalCoordinateSum L (T y,g (T y))) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (hrepresentation y hy).2
  have hmap := norm_fderiv_normal_graph_map_sub_starProjection_le L o g T z (hdiff _ ht).1 hT
  rw [hPeq.fderiv_eq (𝕜 := ℝ)]
  apply hmap.trans
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hfirst _ ht)
  have hprod : ‖fderiv ℝ g (T z)‖*(1+‖fderiv ℝ T z-L.orthogonalProjectionOnto‖) ≤
      a*(1+5*a) := by
    exact mul_le_mul (hfirst _ ht) (add_le_add (le_refl (1 : ℝ)) htan)
      (by positivity) ha0
  have haa : a*a ≤ a/100 := by nlinarith [mul_le_mul_of_nonneg_left ha ha0]
  nlinarith
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finrank_range_fderiv_normal_graph_map_eq
    (L : Submodule ℝ H) [FiniteDimensional ℝ L]
    (o : H) (g : L → Lᗮ) (T : H → L) (z : H)
    (hg : DifferentiableAt ℝ g (T z)) (hT : DifferentiableAt ℝ T z)
    (hclose : ‖fderiv ℝ (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) z -
      L.starProjection‖ < 1) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) z).toLinearMap) =
        Module.finrank ℝ L := by
  let A : H →L[ℝ] L := fderiv ℝ T z
  let B : L →L[ℝ] Lᗮ := fderiv ℝ g (T z)
  let C : L →L[ℝ] H := L.subtypeL+Lᗮ.subtypeL.comp B
  have hd : HasFDerivAt (fun y => o + orthogonalCoordinateSum L (T y, g (T y)))
      (L.subtypeL.comp A+Lᗮ.subtypeL.comp (B.comp A)) z := by
    exact ((L.subtypeL.hasFDerivAt.comp z hT.hasFDerivAt).add
      (Lᗮ.subtypeL.hasFDerivAt.comp z (hg.hasFDerivAt.comp z hT.hasFDerivAt))).const_add o
  have hfactor : fderiv ℝ (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) z =
      C.comp A := by
    rw [hd.fderiv]
    ext w
    rfl
  have hleft (t : L) : L.orthogonalProjectionOnto (C t)=t := by
    change L.orthogonalProjectionOnto ((t : H)+(B t : H))=t
    rw [map_add,L.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (B t).property,add_zero]
  have hCinj : Function.Injective C := by
    intro s t h
    have hh := congrArg L.orthogonalProjectionOnto h
    simpa only [hleft] using hh
  have hsurj := L.surjective_orthogonalProjectionOnto_comp_of_norm_sub_lt_one
    (fderiv ℝ (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) z) hclose
  have hAsurj : Function.Surjective A := by
    intro t
    obtain ⟨w,hw⟩ := hsurj t
    refine ⟨w,?_⟩
    simpa only [hfactor,ContinuousLinearMap.comp_apply,hleft] using hw
  have hrange : LinearMap.range (C.comp A).toLinearMap = LinearMap.range C.toLinearMap := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨A w,rfl⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨w,rfl⟩ := hAsurj t
      exact ⟨w,rfl⟩
  rw [hfactor,hrange]
  exact LinearMap.finrank_range_of_inj hCinj
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finrank_range_fderiv_nearest_map_eq
    (L : Submodule ℝ H) [FiniteDimensional ℝ L] [CompleteSpace Lᗮ]
    (o : H) (g : L → Lᗮ) (W : Set H) (P : H → H) (R a : ℝ)
    (hR : 0 < R) (ha : a ≤ 1 / 100)
    (hg : ContDiffOn ℝ 2 g (ball (0 : L) (4 * R)))
    (hvalue : ∀ t ∈ ball (0 : L) (4 * R), ‖g t‖ ≤ a * R)
    (hfirst : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ g t‖ ≤ a)
    (hsecond : ∀ t ∈ ball (0 : L) (4 * R),
      ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R)
    (hgraph : ∀ t ∈ ball (0 : L) (4 * R),
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hsheet : ∀ y ∈ W ∩ ball o (3 * R),
      ∃ t ∈ ball (0 : L) (4 * R), y = o + orthogonalCoordinateSum L (t, g t))
    (hnearest : ∀ y ∈ ball o R,
      P y ∈ W ∧ IsMinOn (fun w => dist y w) W (P y))
    (z : H) (hz : z ∈ ball o R) (hP : DifferentiableAt ℝ P z) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ P z).toLinearMap) =
      Module.finrank ℝ L := by
  let T : H → L := fun y => L.orthogonalProjectionOnto (P y - o)
  have hrepresentation (y : H) (hy : y ∈ ball o R) :
      T y ∈ ball (0 : L) (4 * R) ∧
        P y = o + orthogonalCoordinateSum L (T y, g (T y)) := by
    obtain ⟨_, _, t, ht, heq⟩ := minimizer_mem_buffered_normal_graph L o g W R a hR ha
      hvalue hgraph hsheet y (P y) hy (hnearest y hy).1 (hnearest y hy).2
    have htT : T y = t := by
      have hsub : P y - o = (t : H) + (g t : H) := by
        rw [heq]
        change (o + ((t : H) + (g t : H))) - o = _
        abel
      change L.orthogonalProjectionOnto (P y - o) = t
      rw [hsub, map_add, L.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g t).property,
        add_zero]
    have ht4 : t ∈ ball (0 : L) (4 * R) := by
      have hh : dist t 0 < 5 * R / 2 := ht
      change dist t 0 < 4 * R
      linarith
    exact ⟨htT.symm ▸ ht4, by simpa only [htT] using heq⟩
  have hT : DifferentiableAt ℝ T z :=
    L.orthogonalProjectionOnto.differentiableAt.comp z (hP.sub_const o)
  have hgT : DifferentiableAt ℝ g (T z) :=
    (hg.contDiffAt (isOpen_ball.mem_nhds (hrepresentation z hz).1)).differentiableAt
      (by norm_num)
  have hevent : P =ᶠ[𝓝 z]
      (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (hrepresentation y hy).2
  have hderiv := hevent.fderiv_eq (𝕜 := ℝ)
  have hbound := norm_fderiv_nearest_map_sub_starProjection_le L o g W P R a
    hR ha hg hvalue hfirst hsecond hgraph hsheet hnearest z hz hP
  have hclose : ‖fderiv ℝ P z - L.starProjection‖ < 1 :=
    hbound.trans_lt (by linarith)
  have hgraphclose :
      ‖fderiv ℝ (fun y => o + orthogonalCoordinateSum L (T y, g (T y))) z -
        L.starProjection‖ < 1 := by
    rw [← hderiv]
    exact hclose
  rw [hderiv]
  exact finrank_range_fderiv_normal_graph_map_eq L o g T z hgT hT hgraphclose
end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_contDiffOn_unique_nearest_buffered_normal_graph_with_bounds
    (L : Submodule ℝ H) [FiniteDimensional ℝ L]
    (o : H) (g : L → Lᗮ) (W : Set H) (R a : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hR : 0 < R) (ha : a ≤ 1 / 100)
    (hg : ContDiffOn ℝ (m + 1 : ℕ) g (ball 0 (4 * R)))
    (hvalue : ∀ t ∈ ball (0 : L) (4 * R), ‖g t‖ ≤ a * R)
    (hfirst : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ g t‖ ≤ a)
    (hsecond : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R)
    (hgraph : ∀ t ∈ ball (0 : L) (4 * R),
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hsheet : ∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
      y = o + orthogonalCoordinateSum L (t, g t)) :
    ∃ P : H → H, ContDiffOn ℝ m P (ball o R) ∧
      ∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun y => dist z y) W (P z) ∧
        (∀ y ∈ W, IsMinOn (fun w => dist z w) W y → y = P z) ∧
        ‖P z - (o + L.starProjection (z - o))‖ ≤ 3 * a * R ∧
        ‖fderiv ℝ P z - L.starProjection‖ ≤ 7 * a ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ P z).toLinearMap) =
          Module.finrank ℝ L := by
  obtain ⟨P, hP, hmin⟩ := exists_contDiffOn_unique_nearest_buffered_normal_graph
    L o g W R a m hm hR ha hg hvalue hfirst hsecond hgraph hsheet
  have hg2 : ContDiffOn ℝ 2 g (ball 0 (4 * R)) := hg.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hgd : DifferentiableOn ℝ g (ball 0 (4 * R)) := hg2.differentiableOn (by norm_num)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨P, hP, ?_⟩
  intro z hz
  have hzmin := hmin z hz
  refine ⟨hzmin.1, hzmin.2.1, hzmin.2.2, ?_, ?_, ?_⟩
  · exact norm_sub_affine_projection_le_of_isMinOn_buffered_normal_graph L o g W R a
      hR ha hgd hvalue hfirst hgraph hsheet z (P z) hz hzmin.1 hzmin.2.1
  · exact norm_fderiv_nearest_map_sub_starProjection_le L o g W P R a hR ha hg2
      hvalue hfirst hsecond hgraph hsheet (fun y hy => ⟨(hmin y hy).1, (hmin y hy).2.1⟩)
      z hz ((hP.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt hm0)
  · exact finrank_range_fderiv_nearest_map_eq L o g W P R a hR ha hg2
      hvalue hfirst hsecond hgraph hsheet (fun y hy => ⟨(hmin y hy).1, (hmin y hy).2.1⟩)
      z hz ((hP.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt hm0)

theorem exists_smooth_unique_nearest_buffered_normal_graph_with_bounds
    (L : Submodule ℝ H) [FiniteDimensional ℝ L]
    (o : H) (g : L → Lᗮ) (W : Set H) (R a : ℝ)
    (hR : 0 < R) (ha : a ≤ 1 / 100)
    (hg : ContDiffOn ℝ ∞ g (ball 0 (4 * R)))
    (hvalue : ∀ t ∈ ball (0 : L) (4 * R), ‖g t‖ ≤ a * R)
    (hfirst : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ g t‖ ≤ a)
    (hsecond : ∀ t ∈ ball (0 : L) (4 * R), ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R)
    (hgraph : ∀ t ∈ ball (0 : L) (4 * R),
      o + orthogonalCoordinateSum L (t, g t) ∈ W)
    (hsheet : ∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
      y = o + orthogonalCoordinateSum L (t, g t)) :
    ∃ P : H → H, ContDiffOn ℝ ∞ P (ball o R) ∧
      ∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun y => dist z y) W (P z) ∧
        (∀ y ∈ W, IsMinOn (fun w => dist z w) W y → y = P z) ∧
        ‖P z - (o + L.starProjection (z - o))‖ ≤ 3 * a * R ∧
        ‖fderiv ℝ P z - L.starProjection‖ ≤ 7 * a ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ P z).toLinearMap) =
          Module.finrank ℝ L := by
  obtain ⟨P, hP, hmin⟩ := exists_smooth_unique_nearest_buffered_normal_graph
    L o g W R a hR ha hg hvalue hfirst hsecond hgraph hsheet
  have hg2 : ContDiffOn ℝ 2 g (ball 0 (4 * R)) := hg.of_le (by simp)
  have hgd : DifferentiableOn ℝ g (ball 0 (4 * R)) := hg2.differentiableOn (by norm_num)
  refine ⟨P, hP, ?_⟩
  intro z hz
  have hzmin := hmin z hz
  refine ⟨hzmin.1, hzmin.2.1, hzmin.2.2, ?_, ?_, ?_⟩
  · exact norm_sub_affine_projection_le_of_isMinOn_buffered_normal_graph L o g W R a
      hR ha hgd hvalue hfirst hgraph hsheet z (P z) hz hzmin.1 hzmin.2.1
  · exact norm_fderiv_nearest_map_sub_starProjection_le L o g W P R a hR ha hg2
      hvalue hfirst hsecond hgraph hsheet (fun y hy => ⟨(hmin y hy).1, (hmin y hy).2.1⟩)
      z hz ((hP.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  · exact finrank_range_fderiv_nearest_map_eq L o g W P R a hR ha hg2
      hvalue hfirst hsecond hgraph hsheet (fun y hy => ⟨(hmin y hy).1, (hmin y hy).2.1⟩)
      z hz ((hP.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))

end DifferentialGeometry.Analysis
