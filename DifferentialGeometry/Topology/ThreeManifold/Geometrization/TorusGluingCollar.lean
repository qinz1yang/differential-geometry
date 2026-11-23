module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.Manifold.Collar.InwardHomotopy
public import DifferentialGeometry.Topology.Manifold.TorusCollar
public import Mathlib.Topology.Connected.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem univ_prod_Ioo_half_subset_signedCollarSource :
    (univ ×ˢ Ioo (-1/2 : ℝ) (1/2) : Set (Torus × ℝ)) ⊆ signedCollarSource := by
  rintro ⟨t, s⟩ ⟨-, h1, h2⟩
  exact ⟨by linarith, by linarith⟩

theorem mem_signedCollarSource {s : ℝ} (p : Torus) (h1 : -1 < s) (h2 : s < 1) :
    (p, s) ∈ signedCollarSource := by
  simp only [signedCollarSource, Set.mem_ofPred_eq]; exact ⟨h1, h2⟩

theorem zero_mem_signedCollarSource (t : Torus) : ((t, 0) : Torus × ℝ) ∈ signedCollarSource :=
  ⟨by norm_num, by norm_num⟩

theorem neg_halfCoord_mem_signedCollarSource {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) : (y.1, -y.2.val 0) ∈ signedCollarSource := by
  have h1 : y.2.val 0 < 1 := hy
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  exact ⟨by linarith, by linarith⟩

end DifferentialGeometry.Topology.ThreeManifold

section halfSpacePointDonor

set_option autoImplicit false

namespace DifferentialGeometry.Topology.ThreeManifold

theorem halfSpacePoint_val_zero (s : ℝ) (hs : 0 ≤ s) : (halfSpacePoint s hs).val 0 = s := rfl

end DifferentialGeometry.Topology.ThreeManifold
end halfSpacePointDonor

section halfSpacePointCoordDonor

set_option autoImplicit false

namespace DifferentialGeometry.Topology.ThreeManifold

theorem halfSpacePoint_coord_eq (h : EuclideanHalfSpace 1) :
    halfSpacePoint (h.val 0) h.2 = h := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  rfl

end DifferentialGeometry.Topology.ThreeManifold
end halfSpacePointCoordDonor

section torusGluingCollarRegularityDonor

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isOpen_halfCollarSource : IsOpen halfCollarSource :=
  isOpen_lt ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const

theorem contMDiff_halfCollar_negCoord :
    ContMDiff halfCollarModel signedCollarModel ∞
      (fun q : Torus × EuclideanHalfSpace 1 => (q.1, -q.2.val 0)) :=
  contMDiff_fst.prodMk (Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd).neg

theorem mfderiv_signedCollarModel_snd_ne_zero (p : Torus × ℝ) :
    mfderiv signedCollarModel 𝓘(ℝ, ℝ) (Prod.snd : Torus × ℝ → ℝ) p ≠ 0 := by
  rw [mfderiv_snd]
  intro h
  have := congrArg (fun L => L ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
    (1 : ℝ))) h
  change (1 : ℝ) = 0 at this
  exact one_ne_zero this

end DifferentialGeometry.Topology.ThreeManifold
end
end torusGluingCollarRegularityDonor

section torusGluingConnectedDonor

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isPreconnected_signedCollarSource : IsPreconnected signedCollarSource := by
  have h : signedCollarSource = (univ : Set Torus) ×ˢ Ioo (-1 : ℝ) 1 := by
    ext p
    simp [signedCollarSource]
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_Ioo

end DifferentialGeometry.Topology.ThreeManifold
end
end torusGluingConnectedDonor

section torusGluingHalfDonor

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem clampHalf_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    DifferentialGeometry.Topology.Manifold.collarHalfPoint s = halfSpacePoint s hs :=
  Subtype.ext (PiLp.ext fun j => by rw [Subsingleton.elim j 0]; exact max_eq_left hs)

theorem clampHalf_zero : DifferentialGeometry.Topology.Manifold.collarHalfPoint 0 = halfZero :=
  clampHalf_of_nonneg le_rfl

end DifferentialGeometry.Topology.ThreeManifold
end
end torusGluingHalfDonor

section torusGluingStripChartsDonor

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem bijective_mfderiv_of_stripCharts {W : CompactCarrier.{u}} {Ψ : Torus × ℝ → W.Carrier}
    (hchart : ∀ a b u v : ℝ, 0 < b → b * (v - u) ≤ 1 →
      ∃ d : PartialDiffeomorph signedCollarModel W.model (Torus × ℝ) W.Carrier ∞,
        d.source = univ ×ˢ Ioo u v ∧ (d : Torus × ℝ → W.Carrier) = fun q => Ψ (q.1, a + b * q.2))
    (q : Torus × ℝ) : Bijective (mfderiv signedCollarModel W.model Ψ q) := by
  obtain ⟨d, hds, hdf⟩ := hchart 0 1 (q.2 - 1 / 2) (q.2 + 1 / 2) one_pos (by linarith)
  have hq : q ∈ d.source := by
    rw [hds]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hdΨ : (d : Torus × ℝ → W.Carrier) = Ψ := by
    rw [hdf]
    funext r
    simp
  have hloc : IsLocalDiffeomorphAt signedCollarModel W.model ∞ Ψ q := by
    rw [← hdΨ]
    exact d.isLocalDiffeomorphAt _ _ _ hq
  obtain ⟨L, hL⟩ := hloc.isInvertible_mfderiv (by simp)
  rw [← hL]
  exact L.bijective

end DifferentialGeometry.Topology.ThreeManifold
end
end torusGluingStripChartsDonor

section halfCollarBoundaryDonor

noncomputable section

open Function Manifold Set

open DifferentialGeometry DifferentialGeometry.Topology

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isBoundaryPoint_halfCollarZero {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (ℓ : PartialDiffeomorph halfCollarModel J (Torus × EuclideanHalfSpace 1) N ∞)
    (hs : ℓ.source = halfCollarSource) (t : Torus) : J.IsBoundaryPoint (ℓ (t, halfZero)) := by
  have hmem : (t, halfZero) ∈ ℓ.source := hs ▸ by
    change (0 : ℝ) < 1
    norm_num
  exact ((ℓ.isLocalDiffeomorphAt halfCollarModel J ∞ hmem).isBoundaryPoint_iff (by simp)).mp
    (DifferentialGeometry.Topology.Manifold.halfCollar_isBoundaryPoint_halfZero t)

end DifferentialGeometry.Topology.ThreeManifold
end
end halfCollarBoundaryDonor
