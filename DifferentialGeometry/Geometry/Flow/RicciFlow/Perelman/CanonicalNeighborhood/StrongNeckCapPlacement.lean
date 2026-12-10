module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrBusemannDiameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannLevel
public import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannProper
public import DifferentialGeometry.Geometry.Neck.SpatialNeckOutwardSubsequence
import all DifferentialGeometry.Geometry.Neck.SpatialNeckOrderedSides

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.SphereSeparation (AxialInterval axialZero sliceImage)
open DifferentialGeometry.Geometry.Metric.Product (SpatialNeckSphere)
open DifferentialGeometry.Geometry.Neck.SpatialNeck (SpatialNeckWitness)
open DifferentialGeometry.Geometry.Neck (SpatialNeckSideData)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps eta t : ℝ} {v p : M}
  {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {yStar : SpatialNeckSphere}
  {W : SpatialNeckWitness h yStar p eta}

namespace StrongNeck

theorem bicollar_zero_sides_eq_of_centralSphere_eq (nk : StrongNeck S D eps v t)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (sides : SpatialNeckSideData W)
    (hsphere : nk.map '' (univ ×ˢ ({0} : Set ℝ)) = W.centralSphere) :
    (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide = sides.lower 0 ∧
      (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).endSide = sides.upper 0 := by
  have heta : 0 < eta := W.epsilon_pos
  have hzero : |(0 : ℝ)| < eta⁻¹ + 1 := by
    rw [abs_zero]
    positivity
  have hslice : sliceImage nk.bicollar (axialZero (inv_pos.mpr nk.eps_pos)) =
      W.centralSphere :=
    (nk.bicollar_slice (axialZero (inv_pos.mpr nk.eps_pos))).trans hsphere
  obtain ⟨hlower, hupper, hlowerOpen, hupperOpen, hdisjoint, hunion,
    hcompact, hnoncompact, _⟩ := sides.slice_spec 0 hzero
  change sides.lower 0 ∪ sides.upper 0 = W.centralSphereᶜ at hunion
  have heq :=
    (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).side_sets_unique_of_core_properties
      (sides.lower 0) (sides.upper 0) hlowerOpen hupperOpen hlower hdisjoint
      (hunion.trans (congrArg compl hslice.symm)) hcompact
  exact ⟨heq.1.symm, heq.2.symm⟩

end StrongNeck

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology NNReal

open DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness (side_data_of_oriented)

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.SphereSeparation (axialZero IsAxiallyOriented)
open DifferentialGeometry.Geometry.Neck.SpatialNeck (SpatialNeckWitness spatialNeckScale spatialNeckBuffer spatialNeckCentralPoint)
open DifferentialGeometry.Geometry.Neck (SpatialNeckSideData spatialNeckControlEpsilon spatialNeckControlEpsilon_pos spatialNeckScale_pos)
open DifferentialGeometry.Geometry.Metric.Cylinder (cylinderAxialScale)
open DifferentialGeometry.Geometry.Metric.Cylinder (cylinderAxialScale_central)
open DifferentialGeometry.Geometry.Neck (spatialNeckReflection_val)
open DifferentialGeometry.Geometry.Comparison.Busemann.Ray (busemann)

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_localCapOfCompactSide_outer_radius :
    ∃ eta C : ℝ, 0 < eta ∧ 0 < C ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        [CompleteSpace M] (J : RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (eps time : ℝ) (v : M) (nk : StrongNeck S J eps v time)
        (psi : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞)
        (ho : IsAxiallyOriented nk.bicollar (nk.bicollarSides psi))
        (core : DifferentialGeometry.Topology.ThreeManifold.CapCore (closure
          (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide))
        (p : M) (hp : p ∈ (nk.bicollarSides psi
          (axialZero (inv_pos.mpr nk.eps_pos))).compactSide),
        eps ≤ eta →
        (∀ x y : M, dist x y = DifferentialGeometry.Geometry.Neck.metricDistance (S.metric time) x y) →
        Geometry.HasNonnegativeSectionalCurvature (S.metric time) →
        ∀ c : ℝ≥0 → M, Isometry c → c 0 = p →
          IsCompact {x : M | busemann c x ≤ 0} ∧
          let cap := nk.localCapOfCompactSide psi ho core p hp
          ∀ x ∈ cap.core.carrier ∪ cap.tube,
            dist p x ≤ dist p v + C / Real.sqrt (S.scalar time v) +
              Metric.diam {x : M | busemann c x ≤ 0} := by
  obtain ⟨eta, heta, hconvert⟩ := Geometry.Neck.exists_spatialNeckWitness_of_spatialNeck
    spatialNeckControlEpsilon_pos
  obtain ⟨Cd, hCd, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound.{u}
    neckCoreDiameterBound_holds
  refine ⟨eta, Cd + 11 * Real.pi * Real.sqrt 2, heta, by positivity, ?_⟩
  intro M _ _ _ _ J S eps time v nk psi ho core p hp heps hintrinsic hsec c hc hc0
  have hsmul : Continuous (fun z : ℝ × ThreeSpace => z.1 • z.2) := continuous_smul
  let _ : SigmaCompactSpace M := psi.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let _ : ConnectedSpace M := psi.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let _ : NoncompactSpace M := psi.symm.toHomeomorph.isClosedEmbedding.noncompactSpace
  let _ : LocallyPathConnectedSpace M := psi.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let g := S.metric time
  let : RiemannianBundle (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle g
  let : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M := by
    refine ⟨fun y z => ?_⟩
    rw [edist_dist, hintrinsic]
    rw [DifferentialGeometry.Geometry.Neck.metricDistance, riemannianEDistOf_eq_riemannianEDist g hnorm]
    exact ENNReal.ofReal_toReal (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top y z)
  have hcomplete : RiemannianMetricComplete g :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_of_isMetricNorm g hnorm
  obtain ⟨W, hW⟩ := hconvert M g hcomplete v eps heps nk.toSpatialNeck
  have hsphere : nk.map '' (univ ×ˢ ({0} : Set ℝ)) = W.centralSphere := by
    rw [W.centralSphere_eq_range]
    ext x
    constructor
    · rintro ⟨⟨y, z⟩, ⟨_, hz⟩, rfl⟩
      have hz0 : z = 0 := hz
      subst z
      refine ⟨y, ?_⟩
      change W.embedding (spatialNeckCentralPoint _ W.epsilon_pos y) = nk.map (y, 0)
      rw [hW]
      change nk.map (Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) _ (y, 0)) = nk.map (y, 0)
      rw [Geometry.Metric.Cylinder.cylinderAxialScale_central]
    · rintro ⟨y, rfl⟩
      refine ⟨(y, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      change nk.map (y, 0) = W.embedding (spatialNeckCentralPoint _ W.epsilon_pos y)
      rw [hW]
      change nk.map (y, 0) = nk.map (Geometry.Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) _ (y, 0))
      rw [Geometry.Metric.Cylinder.cylinderAxialScale_central]
  obtain ⟨B, U, hB, hU, hBop, _hUop, _hBU, hcover, hBc, _hUnc,
    _hcl, hint, hfr, _hUfr, horient⟩ := W.compact_end_sides_of_homeomorph psi.toHomeomorph
  obtain ⟨q, hq⟩ := hU.nonempty
  let rho : C(M, M) := ContinuousMap.const M q
  have hrho : ContinuousMap.Homotopic rho (ContinuousMap.id M) := by
    refine ⟨{
      toFun := fun z => psi.symm ((1 - (z.1 : ℝ)) • psi q + (z.1 : ℝ) • psi z.2)
      continuous_toFun := psi.symm.continuous.comp
        ((hsmul.comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_const)).add
          (hsmul.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (psi.continuous.comp continuous_snd))))
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      simp [rho]
    · intro x
      simp
  have hrange : Disjoint (range rho) W.centralSphere := by
    rw [Set.disjoint_left]
    rintro x ⟨y, rfl⟩ hx
    have hqc : q ∈ B ∪ U := Or.inr hq
    rw [hcover] at hqc
    exact hqc hx
  have hfront : frontier B = W.centralSphere := by
    have heq : frontier B = frontier (closure B) := by
      rw [frontier, frontier, closure_closure, hBop.interior_eq, hint]
    exact heq.trans hfr
  have horiented : ∃ W' : SpatialNeckWitness g nk.toSpatialNeck.center v spatialNeckControlEpsilon,
      W'.centralSphere = W.centralSphere ∧ Nonempty (SpatialNeckSideData W') := by
    rcases horient with ⟨hn, _hp⟩ | ⟨_hn, hpOrient⟩
    · exact ⟨W, rfl, side_data_of_oriented W rho hrho hrange B hB hBop hBc hfront hn⟩
    · refine ⟨W.reflect, W.reflect_centralSphere, ?_⟩
      apply side_data_of_oriented W.reflect rho hrho
        (by rwa [W.reflect_centralSphere]) B hB hBop hBc
        (hfront.trans W.reflect_centralSphere.symm)
      intro z hz
      rw [W.reflect_embedding]
      apply hpOrient
      rw [Geometry.Neck.spatialNeckReflection_val]
      exact neg_pos.mpr hz
  obtain ⟨W', hsphere', ⟨D⟩⟩ := horiented
  have hsides := (nk.bicollar_zero_sides_eq_of_centralSphere_eq psi D
    (hsphere.trans hsphere'.symm)).1
  have hsublevel := D.busemann_sublevel_isCompact hnorm le_rfl hsec hc
  have hzero : IsCompact {x : M | busemann c x ≤ 0} := hsublevel 0
  refine ⟨hzero, ?_⟩
  dsimp only
  intro x hx
  have hscale : 0 < Real.sqrt (S.scalar time v) := Real.sqrt_pos.mpr nk.Q_pos
  have hconstant : 0 ≤ (Cd + 11 * Real.pi * Real.sqrt 2) / Real.sqrt (S.scalar time v) :=
    div_nonneg (by positivity) hscale.le
  have hsum : 11 * Real.pi * spatialNeckScale g v ≤
      (Cd + 11 * Real.pi * Real.sqrt 2) / Real.sqrt (S.scalar time v) := by
    change 11 * Real.pi * (Real.sqrt 2 / Real.sqrt (S.scalar time v)) ≤ _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCd.le) hscale.le
  have hbv : busemann c v ≤ dist p v := by
    have hb := DifferentialGeometry.Geometry.Comparison.Busemann.Ray.abs_busemann_le hc v
    rw [hc0, dist_comm] at hb
    exact (le_abs_self _).trans hb
  have hpzero : p ∈ {x : M | busemann c x ≤ 0} := by
    rw [← hc0]
    exact (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann_ray hc 0).le
  rcases hx with hx | hx
  · by_cases hxzero : busemann c x ≤ 0
    · have hd := Metric.dist_le_diam_of_mem hzero.isBounded hpzero hxzero
      exact hd.trans (le_add_of_nonneg_left
        (add_nonneg (dist_nonneg (x := p) (y := v)) hconstant))
    by_cases hxlow : busemann c x < busemann c v
    · have hxpos : 0 ≤ busemann c x := (lt_of_not_ge hxzero).le
      let a : ℝ≥0 := ⟨busemann c x, hxpos⟩
      obtain ⟨hCa, _hCv, hlevel⟩ :=
        DifferentialGeometry.Geometry.Comparison.Soul.busemann_level_diameter_le_of_compact_sublevel
          g hnorm hsec hc hxlow ⟨x, rfl⟩ (hsublevel (busemann c v))
      have hd := Metric.dist_le_diam_of_mem hCa.isBounded
        (by rfl : x ∈ {z : M | busemann c z = busemann c x})
        (show c a ∈ {z : M | busemann c z = busemann c x} from
          DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann_ray hc a)
      have hdiameter := (D.busemann_level_diam_bounds hnorm le_rfl hsec hc).2
      have hpdist : dist p (c a) = busemann c x := by
        rw [← hc0, hc.dist_eq]
        change |(0 : ℝ) - busemann c x| = busemann c x
        rw [zero_sub, abs_neg, abs_of_nonneg hxpos]
      have htri := dist_triangle p (c a) x
      rw [hpdist, dist_comm (c a) x] at htri
      linarith only [htri, hd, hlevel, hdiameter, hxlow, hbv, hsum,
        Metric.diam_nonneg (s := {z : M | busemann c z ≤ 0})]
    · have hgap := DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon_inverse_gap
        W'.epsilon_pos (le_refl spatialNeckControlEpsilon)
      have h0 : |(0 : ℝ)| < spatialNeckControlEpsilon⁻¹ + 1 := by
        rw [abs_zero]
        exact add_pos (inv_pos.mpr spatialNeckControlEpsilon_pos) zero_lt_one
      have hn : |-(5 * Real.pi)| < spatialNeckControlEpsilon⁻¹ + 1 := by
        rw [abs_neg, abs_of_pos (by positivity : 0 < 5 * Real.pi)]
        linarith only [hgap, Real.pi_pos]
      have hxl : x ∈ closure (D.lower 0) := by
        change x ∈ closure (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide at hx
        rwa [hsides] at hx
      have hxnot : x ∉ D.upper 0 := by
        rwa [D.closure_lower_eq_compl_upper 0 h0] at hxl
      have hxband : x ∈ W'.embedding ''
          {z : spatialNeckBuffer spatialNeckControlEpsilon | -(5 * Real.pi) ≤ z.val.2 ∧ z.val.2 ≤ 0} := by
        by_contra hnot
        have hm : x ∈ (W'.embedding ''
            {z : spatialNeckBuffer spatialNeckControlEpsilon | -(5 * Real.pi) ≤ z.val.2 ∧ z.val.2 ≤ 0})ᶜ := hnot
        rw [(D.ordered_band (-(5 * Real.pi)) 0 hn h0 (neg_neg_of_pos (by positivity))).2.2] at hm
        rcases hm with hm | hm
        · exact hxlow (D.busemann_inward_lt hnorm le_rfl hc hm)
        · exact hxnot hm
      obtain ⟨z, hz, rfl⟩ := hxband
      have hedist := W'.band_edist_lt le_rfl
        (spatialNeckCentralPoint _ W'.epsilon_pos nk.toSpatialNeck.center) z
        (by change |(0 : ℝ)| ≤ 5 * Real.pi; rw [abs_zero]; positivity)
        (abs_le.mpr ⟨hz.1, hz.2.trans (by positivity)⟩)
      rw [W'.marked, riemannianEDistOf_eq_riemannianEDist g hnorm,
        ← IsRiemannianManifold.out (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)] at hedist
      have hd : dist v (W'.embedding z) ≤ 11 * Real.pi * spatialNeckScale g v := by
        have hs := spatialNeckScale_pos g v nk.Q_pos
        exact (edist_le_ofReal (by positivity)).mp hedist.le
      have htri := dist_triangle p v (W'.embedding z)
      exact (htri.trans (add_le_add (le_refl (dist p v)) (hd.trans hsum))).trans
        (le_add_of_nonneg_right (Metric.diam_nonneg (s := {z : M | busemann c z ≤ 0})))
  · have hcore : x ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨z, ⟨hz.1, by constructor <;> linarith only [hz.2.1, hz.2.2]⟩, rfl⟩
    have hv : v ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
      ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩
    have hd := hdiam M J S eps v time nk v hv x hcore
    rw [← hintrinsic] at hd
    have hCdle : Cd / Real.sqrt (S.scalar time v) ≤
        (Cd + 11 * Real.pi * Real.sqrt 2) / Real.sqrt (S.scalar time v) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hscale.le
    have htri := dist_triangle p v x
    exact (htri.trans (add_le_add (le_refl (dist p v)) (hd.trans hCdle))).trans
      (le_add_of_nonneg_right (Metric.diam_nonneg (s := {z : M | busemann c z ≤ 0})))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open DifferentialGeometry.Geometry.Metric.Product (SpatialNeckSphere)
open DifferentialGeometry.Geometry.Neck.SpatialNeck (SpatialNeckWitness spatialNeckBuffer spatialNeckCentralDomain)
open DifferentialGeometry.Geometry.Neck (SpatialNeckSideData spatialNeckControlEpsilon)
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions (StrongNeckWitness)

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun q : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q)]
  [IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M]
  {D : RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {marks : ℕ → SpatialNeckSphere} {centers : ℕ → M} {eps eta t : ℝ}

theorem exists_strongNeck_compactSide_contains_compact_of_disjoint_escaping_family
    (spatial : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) eta)
    (sides : ∀ i : ℕ, SpatialNeckSideData (spatial i))
    (strong : ∀ i : ℕ, StrongNeckWitness S D (marks i) (centers i) t eps)
    (hsphere : ∀ i : ℕ,
      (strong i).embedding '' spatialNeckCentralDomain eps = (spatial i).centralSphere)
    (hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) h)
    (heta : eta ≤ spatialNeckControlEpsilon) (heps : eps < 1 / 11)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) h)
    {c : ℝ≥0 → M} (hc : Isometry c)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (spatial i).core (spatial j).core))
    (hescape : Tendsto centers atTop (cocompact M))
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ThreeSpace ∞) (K : Set M) (hK : IsCompact K) :
    ∃ (i : ℕ) (nk : StrongNeck S D eps (centers i) t),
      K ⊆ (nk.bicollarSides ψ (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
      nk.map.source = spatialNeckBuffer eps ∧
      nk.map.target = range (strong i).embedding ∧
      nk.center = marks i ∧
      (∀ z : spatialNeckBuffer eps, nk.map z.val = (strong i).embedding z) ∧
      nk.map '' (univ ×ˢ ({0} : Set ℝ)) = (spatial i).centralSphere := by
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun q : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q) :=
    hEnorm.isContinuousRiemannianBundle
  obtain ⟨phi, _, _, hexhaust⟩ :=
    Geometry.Neck.exists_outward_spatialNeck_exhaustion spatial sides
      hEnorm heta hsec hc hcores hescape
  obtain ⟨n, hn⟩ := (hexhaust K hK).exists
  obtain ⟨nk, hsource, htarget, hcenter, hmap, hcentral⟩ :=
    (strong (phi n)).exists_strongNeck heps
  have hsphereNk : nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
      (spatial (phi n)).centralSphere := hcentral.trans (hsphere (phi n))
  have hside :=
    (nk.bicollar_zero_sides_eq_of_centralSphere_eq ψ (sides (phi n)) hsphereNk).1
  refine ⟨phi n, nk, ?_, hsource, htarget, hcenter, hmap, hsphereNk⟩
  rw [hside]
  exact hn

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open KappaSolutions

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun q : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q)]
  [IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
  {mark : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere} {centers : ℕ → M} {eps eta t : ℝ}

theorem exists_oriented_strongNeck_of_disjoint_escaping_neckWitnesses
    (strong : ∀ i, StrongNeckWitness S D mark (centers i) t eps)
    (spatial : ∀ i, DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness h mark (centers i) eta)
    (hsphere : ∀ i, (strong i).embedding '' DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralDomain eps = (spatial i).centralSphere)
    (hEnorm : IsMetricNorm h) (heta : eta ≤ DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon) (heps : eps < 1 / 11)
    (hsec : Geometry.HasPositiveSectionalCurvature h)
    {c : ℝ≥0 → M} (hc : Isometry c)
    (hcores : Pairwise fun i j => Disjoint (spatial i).core (spatial j).core)
    (hescape : Tendsto centers atTop (cocompact M))
    (psi : M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace) (p : M) (K : Set M) (hK : IsCompact K) :
    ∃ (i : ℕ) (nk : StrongNeck S D eps (centers i) t),
      nk.map.source = DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps ∧ nk.map.target = range (strong i).embedding ∧
      nk.center = mark ∧ (∀ z : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps, nk.map z.val = (strong i).embedding z) ∧
      nk.map '' (univ ×ˢ ({0} : Set ℝ)) = (spatial i).centralSphere ∧
      ∃ neck : StrongNeck S D eps (centers i) t,
        (neck = nk ∨ neck = nk.axialReflection) ∧
        DifferentialGeometry.Topology.SphereSeparation.IsAxiallyOriented neck.bicollar (neck.bicollarSides psi) ∧
        insert p K ⊆ (neck.bicollarSides psi (axialZero (inv_pos.mpr neck.eps_pos))).compactSide := by
  choose spatial' _hchoice hcentral hcore _himage hside using fun i =>
    (spatial i).exists_ordered_compact_end_sides hsec
  let sides : ∀ i, DifferentialGeometry.Geometry.Neck.SpatialNeckSideData (spatial' i) := fun i => Classical.choice (hside i)
  have hsphere' (i : ℕ) : (strong i).embedding '' DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralDomain eps = (spatial' i).centralSphere :=
    (hsphere i).trans (hcentral i).symm
  have hcores' : Pairwise fun i j => Disjoint (spatial' i).core (spatial' j).core := by
    intro i j hij
    rw [hcore i, hcore j]
    exact hcores hij
  obtain ⟨i, nk, hinside, hsrc, htgt, hcenter, hmap, hcentralNk⟩ :=
    exists_strongNeck_compactSide_contains_compact_of_disjoint_escaping_family spatial' sides strong
      hsphere' hEnorm heta heps hsec.toNonnegative hc hcores' hescape psi (insert p K) (hK.insert p)
  obtain ⟨neck, hneck, ho⟩ := nk.exists_axially_oriented psi
  have hside : (neck.bicollarSides psi (axialZero (inv_pos.mpr neck.eps_pos))).compactSide =
      (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide := by
    rcases hneck with rfl | rfl
    · rfl
    · exact (nk.axialReflection_bicollar_zero_sides psi).1
  exact ⟨i, nk, hsrc, htgt, hcenter, hmap, hcentralNk.trans (hcentral i), neck, hneck, ho,
    hside.symm ▸ hinside⟩

theorem exists_localCap_of_disjoint_escaping_neckWitnesses
    (strong : ∀ i, StrongNeckWitness S D mark (centers i) t eps)
    (spatial : ∀ i, DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness h mark (centers i) eta)
    (hsphere : ∀ i, (strong i).embedding '' DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralDomain eps = (spatial i).centralSphere)
    (hEnorm : IsMetricNorm h) (heta : eta ≤ DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon) (heps : eps < 1 / 11)
    (hsec : Geometry.HasPositiveSectionalCurvature h)
    {c : ℝ≥0 → M} (hc : Isometry c)
    (hcores : Pairwise fun i j => Disjoint (spatial i).core (spatial j).core)
    (hescape : Tendsto centers atTop (cocompact M))
    (psi : M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace) (p : M) (K : Set M) (hK : IsCompact K) :
    ∃ (i : ℕ) (nk : StrongNeck S D eps (centers i) t),
      nk.map.source = DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps ∧ nk.map.target = range (strong i).embedding ∧
      nk.center = mark ∧ (∀ z : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer eps, nk.map z.val = (strong i).embedding z) ∧
      nk.map '' (univ ×ˢ ({0} : Set ℝ)) = (spatial i).centralSphere ∧
      ∃ (neck : StrongNeck S D eps (centers i) t) (U : Set M) (cap : LocalCap S D eps p t U),
        (neck = nk ∨ neck = nk.axialReflection) ∧
        K ⊆ interior cap.core.carrier ∧
        cap.core.carrier = closure (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide ∧
        U = cap.core.carrier ∪ neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        cap.tube = neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧ cap.tubeMap = neck.map ∧
        ∃ j : Fin cap.chain.count, cap.chain.centers j = centers i ∧ HEq (cap.chain.necks j) neck ∧
          cap.chain.lo j = 0 ∧ cap.chain.hi j = 1 ∧ centers i ∈ cap.tube := by
  obtain ⟨i, nk, hsrc, htgt, hcenter, hmap, hcentralNk, _neck, _hneck, _ho, hinside'⟩ :=
    exists_oriented_strongNeck_of_disjoint_escaping_neckWitnesses strong spatial hsphere
      hEnorm heta heps hsec hc hcores hescape psi p K hK
  have hside : (_neck.bicollarSides psi (axialZero (inv_pos.mpr _neck.eps_pos))).compactSide =
      (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide := by
    rcases _hneck with rfl | rfl
    · rfl
    · exact (nk.axialReflection_bicollar_zero_sides psi).1
  have hinside : insert p K ⊆ (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide :=
    hside ▸ hinside'
  have hp : p ∈ (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).compactSide := hinside (mem_insert p K)
  obtain ⟨neck, U, cap, hneck, hU, hcapcore, htube, hcapmap, hchain⟩ := nk.exists_localCap_of_mem_compactSide psi p hp
  refine ⟨i, nk, hsrc, htgt, hcenter, hmap, hcentralNk, neck, U, cap,
    hneck, ?_, hcapcore, ?_, htube, hcapmap, hchain⟩
  · rw [hcapcore]
    intro y hy
    exact (nk.bicollarSides psi (axialZero (inv_pos.mpr nk.eps_pos))).isOpen_compactSide.subset_interior_closure
      (hinside (mem_insert_of_mem p hy))
  · rw [hcapcore]
    exact hU

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
