module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.Corner
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.Comparison
public import DifferentialGeometry.Analysis.Calculus.SupportedMultiplication

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem eventually_pos_chartLine {z : M} (v : EuclideanSpace ℝ (Fin 2)) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f z) (hf0 : f z = 0)
    (hv : 0 < DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) f z v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (DifferentialGeometry.Topology.Manifold.chartLine (𝓡 2) z v t) := by
  have hneg : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) (-f) z v < 0 := by
    unfold DifferentialGeometry.Topology.Manifold.dirDeriv DifferentialGeometry.Topology.Manifold.mderivR
    rw [mfderiv_neg]
    change -(DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) f z v) < 0
    linarith
  have h := DifferentialGeometry.Topology.Manifold.eventually_lt_chartLine (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) v
    hf.neg hneg
  filter_upwards [h] with t ht
  simp only [Pi.neg_apply, hf0, neg_zero, neg_lt_zero] at ht
  exact ht

theorem not_pos_of_sublevel {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) φ z) (hψd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0) (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0)
    (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) φ z v < 0) : ¬ 0 < DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) ψ z v := by
  change ¬ 0 < DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) ψ z v
  apply DifferentialGeometry.Geometry.Boundary.not_pos_of_sublevel (I := 𝓡 2)
    hφd hψd hφ0 hψ0 hφK hψK
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) φ z v < 0 at hv
  exact hv

theorem dirDeriv_neg_of_sublevel {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) φ z) (hψd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0) (hψr : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ψ z ≠ 0)
    (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0) (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) φ z v < 0) :
    DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) ψ z v < 0 := by
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) ψ z v < 0
  apply DifferentialGeometry.Geometry.Boundary.dirDeriv_neg_of_sublevel_of_regular (I := 𝓡 2)
    hφd hψd hφ0 hψ0 hψr hφK hψK
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) φ z v < 0 at hv
  exact hv

theorem hasMFDerivAt_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ U) {z : M} (hz0 : z ∈ U → ψ z = 0) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z (β z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) ψ z) := by
  change HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z
    (β z • mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
  exact DifferentialGeometry.Analysis.hasMFDerivAt_mul_of_tsupport
    (I := 𝓡 2) hU hβU hβ hψ hz0

theorem hasMFDerivAt_sum_mul {J : Type*} [Fintype J] (β ψ : J → M → ℝ) (U : J → Set M)
    (hU : ∀ j, IsOpen (U j)) (hβU : ∀ j, tsupport (β j) ⊆ U j)
    (hβ : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β j))
    (hψ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ j) (U j)) {z : M}
    (hz0 : ∀ j, z ∈ U j → ψ j z = 0) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u) z
      (∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) := by
  change HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u) z
    (∑ j, β j z • mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z)
  exact DifferentialGeometry.Analysis.hasMFDerivAt_finset_sum_mul_of_eq_zero
    (I := 𝓡 2) β ψ U hU hβU hβ hψ hz0

theorem mfderiv_sum_mul_sub_ne_zero {J : Type*} [Fintype J] {K : Set M}
    (β ψ : J → M → ℝ) (U : J → Set M) (hU : ∀ j, IsOpen (U j))
    (hβU : ∀ j, tsupport (β j) ⊆ U j) (hβ : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β j))
    (hψ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ j) (U j)) (hβnn : ∀ j u, 0 ≤ β j u)
    {G : M → ℝ} {z : M} (hG : G =ᶠ[𝓝 z] 0) (hz0 : ∀ j, z ∈ U j → ψ j z = 0)
    (hreg : ∀ j, z ∈ U j → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z ≠ 0)
    (hsign : ∀ j, z ∈ U j → ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ j u ≤ 0) {j₀ : J} (hj₀ : 0 < β j₀ z) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u - G u) z ≠ 0 := by
  classical
  have hmemU : ∀ j, 0 < β j z → z ∈ U j := fun j hj =>
    hβU j (subset_tsupport _ (ne_of_gt hj))
  have hψd : ∀ j, z ∈ U j → MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z := fun j hj =>
    ((hψ j z hj).contMDiffAt ((hU j).mem_nhds hj)).mdifferentiableAt (by simp)
  have hj₀U := hmemU j₀ hj₀
  obtain ⟨w, hw⟩ := DifferentialGeometry.Topology.Manifold.exists_dirDeriv_neg (hreg j₀ hj₀U)
  have h1 := hasMFDerivAt_sum_mul β ψ U hU hβU hβ hψ hz0
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) G z (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (hasMFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hG
  have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u - G u) z
      ((∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
    h1.sub h2
  rw [h3.mfderiv]
  intro h0
  have happ : ((∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) -
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) w = 0 := by
    rw [h0]
    rfl
  simp only [sub_zero, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
  have hterm : ∀ j, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w ≤ 0 := by
    intro j
    rcases (hβnn j z).eq_or_lt with hj | hj
    · rw [← hj, zero_mul]
    · have hjU := hmemU j hj
      have hlt : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) (ψ j) z w < 0 :=
        dirDeriv_neg_of_sublevel (hψd j₀ hj₀U) (hψd j hjU) (hz0 j₀ hj₀U) (hz0 j hjU)
          (hreg j hjU) (hsign j₀ hj₀U) (hsign j hjU) hw
      exact (mul_neg_of_pos_of_neg hj hlt).le
  have hlt₀ : β j₀ z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j₀) z w < 0 := mul_neg_of_pos_of_neg hj₀ hw
  have hsum : ∑ j, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have : ∑ j ∈ Finset.univ.erase j₀, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm j
    linarith
  linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
