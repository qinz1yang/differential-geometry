/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Topology.Manifold.Boundary.DefiningCollar
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Topology.PiecewiseLinear.TwoHandleModelAttachment
import DifferentialGeometry.Topology.Handle.Collar.BoundarySubmanifold

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_twoHandleCollar_of_isSmoothEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → M)
    (hf : IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f)
    (hfbd : range f ⊆ (𝓡∂ 3).boundary M) :
    ∃ (a : ℝ) (V : Set M) (θ : M → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M),
      0 < a ∧ a ≤ 1 / 2 ∧ IsOpen V ∧ MapsTo θ V (twoHandleCollar a) ∧
      MapsTo Θ (twoHandleCollar a) V ∧ (∀ m ∈ V, Θ (θ m) = m) ∧
      (∀ p ∈ twoHandleCollar a, θ (Θ p) = p) ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
        Θ ((u : EuclideanSpace ℝ (Fin 2)), s) = f (u, (s + 1) / 2)) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (twoHandleCollar a) := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let N := S × ℝ
  let J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
      (EuclideanSpace ℝ (Fin 1) × ℝ) := (𝓡 1).prod 𝓘(ℝ, ℝ)
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2) := ⟨by simp⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let _ : (𝓡 1).Boundaryless := inferInstance
  let _ : 𝓘(ℝ, ℝ).Boundaryless := inferInstance
  let _ : J.Boundaryless := ModelWithCorners.range_eq_univ_prod (𝓡 1) 𝓘(ℝ, ℝ)
  let _ : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) S :=
    EuclideanSpace.instChartedSpaceSphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let _ : IsManifold (𝓡 1) ω S :=
    EuclideanSpace.instIsManifoldSphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℝ) N :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) S ℝ ℝ
  let _ : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ω N := IsManifold.prod S ℝ
  let _ : IsManifold J ∞ N := inferInstanceAs
    (IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (S × ℝ))
  obtain ⟨a₀, V₀, θ₀, Θ₀, ha₀, hV₀, -, hθ₀V, hΘ₀V, hΘ₀θ₀, hθ₀Θ₀, hzero₀, hθ₀s, hΘ₀s, _⟩ :=
    DifferentialGeometry.Topology.exists_collar_of_isSmoothEmbedding_boundary
      (n := 2) (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (H := EuclideanSpace ℝ (Fin 1) × ℝ) (J := J) (M := M) (N := N) f hf hfbd
  obtain ⟨u₀, hu₀⟩ : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let s₀ : S := ⟨u₀, hu₀⟩
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have haa : a ≤ a₀ := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  let ψ : N × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => ((1 + q.2) • (q.1.1 : EuclideanSpace ℝ (Fin 2)), 2 * q.1.2 - 1)
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ → N × ℝ :=
    fun p => ((DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1,
      (p.2 + 1) / 2), ‖p.1‖ - 1)
  let O : Set (N × ℝ) :=
    {q | q.1.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) ∧ q.2 < a}
  let W : Set M := V₀ ∩ θ₀ ⁻¹' O
  have hO : IsOpen O := by
    dsimp [O]
    exact (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt continuous_snd continuous_const)
  have hW : IsOpen W := hθ₀s.continuousOn.isOpen_inter_preimage hV₀ hO
  have hθmemV : ∀ m ∈ W, θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a := by
    intro m hm
    have h0 : θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a₀ := by
      rw [← hθ₀V]
      exact ⟨m, hm.1, rfl⟩
    exact ⟨mem_univ _, ⟨h0.2.1, hm.2.2⟩⟩
  have hφ_mem : MapsTo φ (twoHandleCollar a) (univ ×ˢ Ico (0 : ℝ) a) := by
    intro p hp
    refine ⟨mem_univ _, ⟨by change 0 ≤ ‖p.1‖ - 1; linarith [hp.1],
      by change ‖p.1‖ - 1 < a; linarith [hp.2.1]⟩⟩
  have hφ_mem₀ : MapsTo φ (twoHandleCollar a) (univ ×ˢ Ico (0 : ℝ) a₀) := by
    intro p hp
    refine ⟨mem_univ _, ⟨by change 0 ≤ ‖p.1‖ - 1; linarith [hp.1],
      by change ‖p.1‖ - 1 < a₀; linarith [hp.2.1]⟩⟩
  have hψφ : ∀ p ∈ twoHandleCollar a, ψ (φ p) = p := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hp0 : p.1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      linarith
    apply Prod.ext
    · change (1 + (‖p.1‖ - 1)) •
        (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1 :
          EuclideanSpace ℝ (Fin 2)) = p.1
      rw [show 1 + (‖p.1‖ - 1) = ‖p.1‖ by ring]
      exact DifferentialGeometry.Topology.Manifold.norm_smul_sphereDirection s₀ hp0
    · change 2 * ((p.2 + 1) / 2) - 1 = p.2
      ring
  have hφψ : ∀ q : N × ℝ, q.2 ∈ Ico (0 : ℝ) a → q.1.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) →
      φ (ψ q) = q := by
    rintro ⟨⟨x, s⟩, t⟩ ⟨ht0, hta⟩ hs
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change (DifferentialGeometry.Topology.Manifold.sphereDirection s₀
          ((1 + t) • (x : EuclideanSpace ℝ (Fin 2))) :
            EuclideanSpace ℝ (Fin 2)) = x
        have htpos : (0 : ℝ) < 1 + t := by linarith
        exact congrArg Subtype.val
          (DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ x htpos)
      · change (2 * s - 1 + 1) / 2 = s
        ring
    · change ‖(1 + t) • (x : EuclideanSpace ℝ (Fin 2))‖ - 1 = t
      have htpos : (0 : ℝ) < 1 + t := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      simp only [norm_eq_of_mem_sphere x, mul_one]
      ring
  have hθ_mem : MapsTo (fun m => ψ (θ₀ m)) W (twoHandleCollar a) := by
    intro m hm
    have hq : θ₀ m ∈ univ ×ˢ Ico (0 : ℝ) a := hθmemV m hm
    obtain ⟨ht0, hta⟩ := hq.2
    simp only [twoHandleCollar, Set.mem_ofPred_eq, ψ]
    constructor
    · rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + (θ₀ m).2),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    constructor
    · rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + (θ₀ m).2),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    · rw [abs_lt]
      constructor <;> linarith [hm.2.1.1, hm.2.1.2]
  have hΘ_mem : MapsTo (fun p => Θ₀ (φ p)) (twoHandleCollar a) W := by
    intro p hp
    have hq₀ : φ p ∈ univ ×ˢ Ico (0 : ℝ) a₀ := hφ_mem₀ hp
    refine ⟨?_, ?_⟩
    · rw [← hΘ₀V]
      exact ⟨φ p, hq₀, rfl⟩
    · change θ₀ (Θ₀ (φ p)) ∈ O
      rw [hθ₀Θ₀ (φ p) hq₀.2]
      constructor
      · change (p.2 + 1) / 2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)
        constructor <;> linarith [abs_lt.mp hp.2.2]
      · change ‖p.1‖ - 1 < a
        linarith [hp.2.1]
  have hΘθ : ∀ m ∈ W, (fun p => Θ₀ (φ p)) ((fun m => ψ (θ₀ m)) m) = m := by
    intro m hm
    change Θ₀ (φ (ψ (θ₀ m))) = m
    rw [hφψ (θ₀ m) (hθmemV m hm).2 hm.2.1]
    exact hΘ₀θ₀ m hm.1
  have hθΘ : ∀ p ∈ twoHandleCollar a, (fun m => ψ (θ₀ m)) ((fun p => Θ₀ (φ p)) p) = p := by
    intro p hp
    change ψ (θ₀ (Θ₀ (φ p))) = p
    rw [hθ₀Θ₀ (φ p) (hφ_mem₀ hp).2]
    exact hψφ p hp
  have hzero : ∀ (u : S) (s : ℝ),
      (fun p => Θ₀ (φ p)) ((u : EuclideanSpace ℝ (Fin 2)), s) = f (u, (s + 1) / 2) := by
    intro u s
    have hu : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere u
    have hdir : DifferentialGeometry.Topology.Manifold.sphereDirection s₀
        (u : EuclideanSpace ℝ (Fin 2)) = u := by
      have h := DifferentialGeometry.Topology.Manifold.sphereDirection_pos_smul s₀ u one_pos
      rw [one_smul] at h
      exact h
    have hphi : φ ((u : EuclideanSpace ℝ (Fin 2)), s) = ((u, (s + 1) / 2), 0) := by
      apply Prod.ext
      · apply Prod.ext
        · exact hdir
        · rfl
      · simp only [φ, hu, sub_self]
    change Θ₀ (φ ((u : EuclideanSpace ℝ (Fin 2)), s)) = f (u, (s + 1) / 2)
    rw [hphi, hzero₀]
  have hψs : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ ψ := by
    have hq2 : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => q.2) := contMDiff_snd
    have hq1 : ContMDiff (J.prod 𝓘(ℝ, ℝ)) J ∞
        (fun q : N × ℝ => q.1) := contMDiff_fst
    have hs2 : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun q : N => q.2) := contMDiff_snd
    have hcoef : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => 1 + q.2) :=
      contMDiff_const.add hq2
    have hSfst : ContMDiff J (𝓡 1) ∞ (fun q : N => q.1) := contMDiff_fst
    have hsphere : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : N × ℝ => ((q.1.1 : S) : EuclideanSpace ℝ (Fin 2))) :=
      contMDiff_coe_sphere.comp (hSfst.comp hq1)
    have hfirst : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : N × ℝ => (1 + q.2) • ((q.1.1 : S) : EuclideanSpace ℝ (Fin 2))) :=
      hcoef.smul hsphere
    have hax : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => q.1.2) := hs2.comp hq1
    have hsecond : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : N × ℝ => 2 * q.1.2 - 1) :=
      (contMDiff_const.mul hax).sub contMDiff_const
    simpa only [ψ] using hfirst.prodMk_space hsecond
  have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ φ
      (twoHandleCollar a) := by
    have hdir : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
          DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1)
        (twoHandleCollar a) :=
      (DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection s₀).comp
        contDiff_fst.contMDiff.contMDiffOn (by
          intro p hp h0
          have hp1 : 1 ≤ ‖p.1‖ := hp.1
          rw [mem_singleton_iff.mp h0] at hp1
          norm_num at hp1)
    have hax : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.2 + 1) / 2) (twoHandleCollar a) :=
      ((contDiff_snd.add contDiff_const).div_const 2).contMDiff.contMDiffOn
    have hN : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) J ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
          (DifferentialGeometry.Topology.Manifold.sphereDirection s₀ p.1, (p.2 + 1) / 2))
        (twoHandleCollar a) := by
      simpa only [J] using hdir.prodMk hax
    have hheight : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖ - 1) (twoHandleCollar a) := by
      intro p hp
      have hp0 : p.1 ≠ 0 := by
        intro h
        have hp1 : 1 ≤ ‖p.1‖ := hp.1
        rw [h] at hp1
        norm_num at hp1
      have hnorm : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) p :=
        (contDiffAt_norm ℝ hp0).comp p contDiffAt_fst
      exact (hnorm.sub contDiffAt_const).contMDiffAt.contMDiffWithinAt
    simpa only [φ] using hN.prodMk hheight
  have hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (fun m => ψ (θ₀ m)) W :=
    hψs.comp_contMDiffOn (hθ₀s.mono inter_subset_left)
  have hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞
      (fun p => Θ₀ (φ p)) (twoHandleCollar a) :=
    hΘ₀s.comp hφs (fun p hp => hφ_mem₀ hp)
  exact ⟨a, W, (fun m => ψ (θ₀ m)), (fun p => Θ₀ (φ p)), ha, ha2, hW,
    hθ_mem, hΘ_mem, hΘθ, hθΘ, hzero, hθs, hΘs⟩


end DifferentialGeometry.Topology.PiecewiseLinear
