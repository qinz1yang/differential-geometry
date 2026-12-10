module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
public import DifferentialGeometry.Topology.ProjectiveSpace.AntipodalCylinderOrientation
public import Mathlib.Geometry.Manifold.Sheaf.Basic

public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

open DifferentialGeometry.Topology.ProjectiveSpace

open Set _root_.Manifold
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.Manifold ContDiff

universe u

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

variable {X : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel)}
  {L : PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps X L subseq)

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth

private theorem productProjection_localDiffeomorph :
    IsLocalDiffeomorph CI CI ∞ SphereAntipodalQuotient.productProjection :=
  Topology.Manifold.isLocalDiffeomorph_prod_real SphereAntipodalQuotient.proj
    SphereAntipodalQuotient.isLocalDiffeomorph_proj

include Phi in
theorem pointedLimit_not_antipodalProduct_diffeomorph
    (orient : ∀ k, TangentOrientationSection (X.obj k).M) :
    ¬ Nonempty ((SphereAntipodalQuotient × ℝ) ≃ₘ⟮CI, ThreeModel⟯ L.M) := by
  rintro ⟨d⟩
  let q : S × ℝ → L.M := d ∘ SphereAntipodalQuotient.productProjection
  have hq : IsLocalDiffeomorph CI ThreeModel ∞ q :=
    isLocalDiffeomorph_comp d.isLocalDiffeomorph productProjection_localDiffeomorph
  have hcompact : IsCompact (Set.range (fun y : S => q (y, 0))) :=
    isCompact_range (hq.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨k, hk⟩ := Phi.source_exhausts.subset _ hcompact
  have hsource (y : S) : q (y, 0) ∈ (Phi.partialDiffeomorph k).source :=
    hk k le_rfl (Set.mem_range_self y)
  let f : S × ℝ → (X.obj (subseq k)).M := (Phi.partialDiffeomorph k) ∘ q
  have hf (y : S) : IsLocalDiffeomorphAt CI ThreeModel ∞ f (y, 0) :=
    IsLocalDiffeomorphAt.comp (P := (X.obj (subseq k)).M) ThreeModel (hq (y, 0))
      ((Phi.partialDiffeomorph k).isLocalDiffeomorphAt ThreeModel ThreeModel ∞ (hsource y))
  apply ProjectiveSpace.not_antipodal_product_localDiffeomorphAt_zero (orient (subseq k)) f hf
  intro p
  apply congrArg (fun z => (Phi.partialDiffeomorph k) (d z))
  exact (SphereAntipodalQuotient.productProjection_eq_iff p (-p.1, p.2)).mpr
    (Or.inr rfl) |>.symm

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
