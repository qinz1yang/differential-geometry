module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMap
public import DifferentialGeometry.Analysis.Calculus.SmoothTransitionStretch
public import DifferentialGeometry.Topology.Manifold.Orientation.PartialDiffeomorphism
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : ConnectedClosedOrientedManifold.{u} 3} {F : CollaredTorusFamily M.Carrier}

theorem isPreconnected_collarImage (i : Fin F.count) :
    IsPreconnected (F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ ?_
  exact (F.collar i).toOpenPartialHomeomorph.continuousOn.mono
    (by change _ ⊆ (F.collar i).source; rw [F.source_eq]
        exact GraphManifold.Seifert.TorusPresentation.prod_univ_Ioo_subset_signedCollarSource le_rfl le_rfl)

theorem gPlus_target (i : Fin F.count) :
    (gPlus F i).target = F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  ext z
  constructor
  · intro hz
    have hy : (gPlus F i).symm z ∈ (gPlus F i).source := (gPlus F i).map_target hz
    have hzy : gPlus F i ((gPlus F i).symm z) = z := (gPlus F i).right_inv hz
    have h2 : phiPlus ((F.collar i).symm ((gPlus F i).symm z)) ∈ (F.collar i).source :=
      hy.2
    rw [F.source_eq] at h2
    refine ⟨_, ⟨trivial, h2.1, h2.2⟩, ?_⟩
    exact hzy
  · rintro ⟨q, ⟨-, h1, h2⟩, rfl⟩
    have hp : (q.1, Analysis.Calculus.collarStretch q.2) ∈ signedCollarSource := by
      have := strictMono_psi h1
      have h3 := psi_lt_one h2
      rw [psi_neg_one] at this
      exact ⟨by change -1 < Analysis.Calculus.collarStretch q.2; linarith, h3⟩
    have hy := mem_source_gPlus i hp (by change -1 < collarStretchSymm (Analysis.Calculus.collarStretch q.2); rw [rho_psi]; exact h1)
      (by change collarStretchSymm (Analysis.Calculus.collarStretch q.2) < 1; rw [rho_psi]; exact h2)
    have := (gPlus F i).map_source hy
    rwa [gPlus_apply i hp, show ((q.1, Analysis.Calculus.collarStretch q.2).2 : ℝ) = Analysis.Calculus.collarStretch q.2 from rfl, rho_psi] at this

theorem gMinus_target (i : Fin F.count) :
    (gMinus F i).target = F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  ext z
  constructor
  · intro hz
    have hy : (gMinus F i).symm z ∈ (gMinus F i).source := (gMinus F i).map_target hz
    have hzy : gMinus F i ((gMinus F i).symm z) = z := (gMinus F i).right_inv hz
    have h2 : phiMinus ((F.collar i).symm ((gMinus F i).symm z)) ∈ (F.collar i).source :=
      hy.2
    rw [F.source_eq] at h2
    refine ⟨_, ⟨trivial, h2.1, h2.2⟩, ?_⟩
    exact hzy
  · rintro ⟨q, ⟨-, h1, h2⟩, rfl⟩
    have h3 := psi_lt_one (show -q.2 < 1 by linarith)
    have h4 := strictMono_psi (show -1 < -q.2 by linarith)
    rw [psi_neg_one] at h4
    have hp : (q.1, -Analysis.Calculus.collarStretch (-q.2)) ∈ signedCollarSource :=
      ⟨by change -1 < -Analysis.Calculus.collarStretch (-q.2); linarith, by change -Analysis.Calculus.collarStretch (-q.2) < 1; linarith⟩
    have hr : -collarStretchSymm (-(-Analysis.Calculus.collarStretch (-q.2))) = q.2 := by
      rw [neg_neg, rho_psi]; ring
    have hy := mem_source_gMinus i hp
      (by change -1 < -collarStretchSymm (-(-Analysis.Calculus.collarStretch (-q.2))); rw [hr]; exact h1)
      (by change -collarStretchSymm (-(-Analysis.Calculus.collarStretch (-q.2))) < 1; rw [hr]; exact h2)
    have := (gMinus F i).map_source hy
    rwa [gMinus_apply i hp, show ((q.1, -Analysis.Calculus.collarStretch (-q.2)).2 : ℝ) = -Analysis.Calculus.collarStretch (-q.2) from rfl, hr] at this

theorem gPlus_eventuallyEq_id (i : Fin F.count) {q : Torus × ℝ} (h1 : 7 / 8 < q.2) (h2 : q.2 < 1) :
    gPlus F i =ᶠ[nhds (F.collar i q)] id := by
  have hq : q ∈ signedCollarSource := ⟨by linarith, h2⟩
  have hopen := isOpen_collarImage i (a := 7/8) (b := 1) (by norm_num) le_rfl
  refine Filter.eventually_of_mem (hopen.mem_nhds ⟨q, ⟨trivial, h1, h2⟩, rfl⟩) ?_
  rintro z ⟨q', ⟨-, h1', h2'⟩, rfl⟩
  have hq' : q' ∈ signedCollarSource := ⟨by linarith, h2'⟩
  rw [gPlus_apply i hq', rho_of_ge h1'.le]
  rfl

theorem gMinus_eventuallyEq_id (i : Fin F.count) {q : Torus × ℝ} (h1 : -1 < q.2) (h2 : q.2 < -7 / 8) :
    gMinus F i =ᶠ[nhds (F.collar i q)] id := by
  have hq : q ∈ signedCollarSource := ⟨h1, by linarith⟩
  have hopen := isOpen_collarImage i (a := -1) (b := -7/8) le_rfl (by norm_num)
  refine Filter.eventually_of_mem (hopen.mem_nhds ⟨q, ⟨trivial, h1, h2⟩, rfl⟩) ?_
  rintro z ⟨q', ⟨-, h1', h2'⟩, rfl⟩
  have hq' : q' ∈ signedCollarSource := ⟨h1', by linarith⟩
  rw [gMinus_apply i hq', rho_of_ge (by linarith : (7:ℝ)/8 ≤ -q'.2)]
  simp

theorem gPlus_orientation (i : Fin F.count) {y : M.Carrier}
    (hy : y ∈ (gPlus F i).source) :
    Orientation.map (Fin 3)
      (((gPlus F i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (M.orientation.orientation y) =
      M.orientation.orientation (gPlus F i y) := by
  have hq0 : ((1 : Torus), (15/16 : ℝ)) ∈ signedCollarSource := ⟨by norm_num, by norm_num⟩
  have hy0 := mem_source_gPlus i hq0
    (by change -1 < collarStretchSymm (15/16); rw [rho_of_ge (by norm_num)]; norm_num)
    (by change collarStretchSymm (15/16) < 1; rw [rho_of_ge (by norm_num)]; norm_num)
  refine orientation_propagate (gPlus F i) ?_ M.orientation hy0
    (orientation_of_eventuallyEq_id _ M.orientation hy0
      (gPlus_eventuallyEq_id i (q := ((1 : Torus), (15/16 : ℝ)))
        (by norm_num) (by norm_num))) hy
  rw [gPlus_target]; exact isPreconnected_collarImage i

theorem gMinus_orientation (i : Fin F.count) {y : M.Carrier}
    (hy : y ∈ (gMinus F i).source) :
    Orientation.map (Fin 3)
      (((gMinus F i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (M.orientation.orientation y) =
      M.orientation.orientation (gMinus F i y) := by
  have hq0 : ((1 : Torus), (-15/16 : ℝ)) ∈ signedCollarSource := ⟨by norm_num, by norm_num⟩
  have hr : -collarStretchSymm (-(-15/16 : ℝ)) = -15/16 := by
    rw [show -(-15/16 : ℝ) = 15/16 by norm_num, rho_of_ge (by norm_num)]
    norm_num
  have hy0 := mem_source_gMinus i hq0
    (by change -1 < -collarStretchSymm (-(-15/16 : ℝ)); rw [hr]; norm_num)
    (by change -collarStretchSymm (-(-15/16 : ℝ)) < 1; rw [hr]; norm_num)
  refine orientation_propagate (gMinus F i) ?_ M.orientation hy0
    (orientation_of_eventuallyEq_id _ M.orientation hy0
      (gMinus_eventuallyEq_id i (q := ((1 : Torus), (-15/16 : ℝ)))
        (by norm_num) (by norm_num))) hy
  rw [gMinus_target]; exact isPreconnected_collarImage i

section Local

variable (F)

theorem rmapK_local (x : (cutCarrier F).Carrier) :
    ∃ u : Set (cutCarrier F).Carrier, IsOpen u ∧ x ∈ u ∧
      ((∀ y ∈ u, rmapK F y = cutIncl F y) ∨
       ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞,
        cutIncl F x ∈ G.source ∧
        (∀ (y : M.Carrier) (hy : y ∈ G.source),
          Orientation.map (Fin 3)
            ((G.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
              (by simp)).toLinearEquiv (M.orientation.orientation y) =
            M.orientation.orientation (G y)) ∧
        ∀ y ∈ u, rmapK F y = G (cutIncl F y)) := by
  have hval := contMDiff_cutIncl F
  by_cases hs : ∃ i, cutIncl F x ∈ slab F i
  · obtain ⟨i, q, ⟨-, hq1, hq2⟩, hxq⟩ := hs
    have hqs : q ∈ signedCollarSource := ⟨by linarith [hq1], by linarith [hq2]⟩
    have hge := half_le_abs_of_mem_cut F (x := x) i hqs hxq.symm
    rcases lt_or_gt_of_ne (show q.2 ≠ 0 by
      intro h0; rw [h0, abs_zero] at hge; linarith) with hneg | hpos
    · refine ⟨cutIncl F ⁻¹' (F.collar i '' (univ ×ˢ Ioo (-1 : ℝ) 0)),
        (isOpen_collarImage i le_rfl (by norm_num)).preimage hval.continuous,
        ⟨q, ⟨trivial, hqs.1, hneg⟩, hxq⟩, Or.inr ⟨gMinus F i, ?_, fun y hy => gMinus_orientation i hy, ?_⟩⟩
      · rw [← hxq]; exact mem_source_gMinus i hqs (neg_one_lt_neg_collarStretchSymm_neg hqs.1)
          (neg_collarStretchSymm_neg_lt_one hneg.le)
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        have hq' : q' ∈ signedCollarSource := ⟨h1, by linarith⟩
        exact rmap_eq_gMinus (x := y) i hq' h2 hyq.symm
    · refine ⟨cutIncl F ⁻¹' (F.collar i '' (univ ×ˢ Ioo (0 : ℝ) 1)),
        (isOpen_collarImage i (by norm_num) le_rfl).preimage hval.continuous,
        ⟨q, ⟨trivial, hpos, hqs.2⟩, hxq⟩, Or.inr ⟨gPlus F i, ?_, fun y hy => gPlus_orientation i hy, ?_⟩⟩
      · rw [← hxq]; exact mem_source_gPlus i hqs (neg_one_lt_collarStretchSymm hpos.le)
          (rho_lt_one hqs.2)
      · rintro y ⟨q', ⟨-, h1, h2⟩, hyq⟩
        have hq' : q' ∈ signedCollarSource := ⟨by linarith, h2⟩
        exact rmap_eq_gPlus (x := y) i hq' h1 hyq.symm
  · refine ⟨cutIncl F ⁻¹' (⋃ i, slab F i)ᶜ,
      (isClosed_iUnion_of_finite isClosed_slab).isOpen_compl.preimage hval.continuous,
      fun h => hs (mem_iUnion.mp h), Or.inl ?_⟩
    intro y hy
    exact rmap_eq_val (x := y) (fun i h => hy (mem_iUnion.mpr ⟨i, h⟩))

theorem rmapK_mfderiv_bijective (x : (cutCarrier F).Carrier) :
    Bijective (mfderiv (cutCarrier F).model (𝓡 3) (rmapK F) x) := by
  obtain ⟨u, hu, hxu, h | ⟨G, hG, -, h⟩⟩ := rmapK_local F x
  · have he : rmapK F =ᶠ[nhds x] cutIncl F :=
      Filter.eventually_of_mem (hu.mem_nhds hxu) h
    rw [he.mfderiv_eq]
    exact cutIncl_mfderiv_bijective F x
  · have he : rmapK F =ᶠ[nhds x] G ∘ cutIncl F :=
      Filter.eventually_of_mem (hu.mem_nhds hxu) h
    rw [he.mfderiv_eq]
    have hL := G.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hG
    have hdG : MDifferentiableAt (𝓡 3) (𝓡 3) G (cutIncl F x) :=
      hL.mdifferentiableAt (by simp)
    have hdι : MDifferentiableAt (cutCarrier F).model (𝓡 3) (cutIncl F) x :=
      ((contMDiff_cutIncl F) x).mdifferentiableAt (by simp)
    rw [mfderiv_comp x hdG hdι]
    exact (hL.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (cutIncl_mfderiv_bijective F x)

set_option backward.isDefEq.respectTransparency false in
theorem rmapK_oriented (x : (cutCarrier F).Carrier) :
    Orientation.map (Fin 3)
      (Manifold.differentialEquivOfBijective (cutCarrier F).model (𝓡 3) (rmapK F)
        (rmapK_mfderiv_bijective F) x).toLinearEquiv
      ((cutCarrier F).orientation.orientation x) =
      M.orientation.orientation (rmapK F x) := by
  obtain ⟨D0, hD0, hO0⟩ := cutIncl_oriented F x
  obtain ⟨u, hu, hxu, h | ⟨G, hG, hGo, h⟩⟩ := rmapK_local F x
  · have he : rmapK F =ᶠ[nhds x] cutIncl F :=
      Filter.eventually_of_mem (hu.mem_nhds hxu) h
    have key : ∀ (w : M.Carrier) (_ : w = cutIncl F x)
        (L : TangentSpace (cutCarrier F).model x ≃ₗ[ℝ] TangentSpace (𝓡 3) w),
        (∀ v, L v = D0 v) →
        Orientation.map (Fin 3) L ((cutCarrier F).orientation.orientation x) =
          M.orientation.orientation w := by
      rintro w rfl L hL
      have : L = D0.toLinearEquiv := LinearEquiv.ext hL
      rw [this]; exact hO0
    refine key (rmapK F x) (h x hxu) _ (fun v => ?_)
    change mfderiv (cutCarrier F).model (𝓡 3) (rmapK F) x v = D0 v
    rw [he.mfderiv_eq, ← hD0]; rfl
  · have he : rmapK F =ᶠ[nhds x] G ∘ cutIncl F :=
      Filter.eventually_of_mem (hu.mem_nhds hxu) h
    have hL := G.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hG
    have hdG : MDifferentiableAt (𝓡 3) (𝓡 3) G (cutIncl F x) :=
      hL.mdifferentiableAt (by simp)
    have hdι : MDifferentiableAt (cutCarrier F).model (𝓡 3) (cutIncl F) x :=
      ((contMDiff_cutIncl F) x).mdifferentiableAt (by simp)
    have key : ∀ (w : M.Carrier) (_ : w = G (cutIncl F x))
        (L : TangentSpace (cutCarrier F).model x ≃ₗ[ℝ] TangentSpace (𝓡 3) w),
        (∀ v, L v = (hL.mfderivToContinuousLinearEquiv (by simp)) (D0 v)) →
        Orientation.map (Fin 3) L ((cutCarrier F).orientation.orientation x) =
          M.orientation.orientation w := by
      rintro w rfl L hL'
      have : L = D0.toLinearEquiv.trans (hL.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv :=
        LinearEquiv.ext hL'
      rw [this]
      have hmap : Orientation.map (Fin 3)
          (D0.toLinearEquiv.trans (hL.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)
            ((cutCarrier F).orientation.orientation x) =
          Orientation.map (Fin 3) (hL.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
            (Orientation.map (Fin 3) D0.toLinearEquiv ((cutCarrier F).orientation.orientation x)) := by
        generalize (cutCarrier F).orientation.orientation x = o
        induction o using Module.Ray.ind with
        | h v hv => rfl
      rw [hmap, hO0]
      exact hGo _ hG
    refine key (rmapK F x) (h x hxu) _ (fun v => ?_)
    change mfderiv (cutCarrier F).model (𝓡 3) (rmapK F) x v = _
    rw [he.mfderiv_eq, mfderiv_comp x hdG hdι, ← hD0]; rfl

end Local

end DifferentialGeometry.RicciFlow.LongTime
