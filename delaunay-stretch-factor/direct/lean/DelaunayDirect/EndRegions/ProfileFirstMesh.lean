import DelaunayDirect.EndRegions.ProfileFirstEntry
import DelaunayDirect.EndRegions.ProfileRatMesh

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstMesh

open DirectModel Real Set ProfileRatInterval
open scoped Pointwise

variable {a : ℝ}

def data : ProfileRatMesh where
  vt := ball 26818491721890627904394655980436761826404824929 158 494780235 39
  cosine := ball 758013223799753 50 793941711 41
  sine := ball 3330024025238261 52 180724963 39
  a := ball 195991847051705859675258514212175683939773519789 157 316288105 39
  b := ball 430505391555951251919112417048365868778252280753 158 287987011 39
  pl := ball 423939346193521505218504414968923438719303184427 159 545259521 189
  ph := ball 882954731682984680473897265923037669910348749885 160 545259521 189
  fpLo := ball (-28759190628833232508987041240763098109059325109) 159 351243225 37
  fpHi := ball 33070670250571311523961683738326039953628477111 159 362873739 37
  pt := ball 865416712035013845455453047930442273674477559369 160 824633723 36
  ht := ball (-311144737233950217418616979014621010840141325917) 160 727755899 34
  z := ProfileRoot.z
  zz := ball 123060635447132551467488429680142780962159603391 157 898513627 36
  zp := ball 1416118431715005846169199034254976135712435333135 160 1036112389 34

def narrowState := ball 856976350809789945199874860828139509926346044737 163 639139895 42
def nextZ := ball 492934005866516048568278522936515936414904251129 159 518056197 43

theorem check : data.Check 0 ProfileRoot.v (ProfileFirstEntry.bracket 6) := by
  decide +kernel

theorem test (ha : IsCosineRoot a) :
    IsProfileMeshTest (profileTime a 0) ProfileRoot.v.real.center ProfileRoot.v.real.radius
      (ProfileFirstEntry.bracket 6).real.center data.real :=
  check.test ha (by decide)

theorem narrow_round :
    profileNarrowTube ProfileRoot.v.real.center ProfileRoot.v.real.radius data.ht.real
      ProfileRoot.z.real ⊆ (narrowState.real : Set ℝ) :=
  ProfileRatInterval.narrow_subset (by decide +kernel)

theorem nextZ_round :
    ProfileRoot.z.real + ProfileInterval.mul (NonemptyInterval.pure (1 / 1024)) data.zp.real ≤
      nextZ.real :=
  nextZ_le (by decide +kernel)

theorem exists_solution (ha : IsCosineRoot a) :
    let t := r0_of a
    let J := profileCell t
    let q := (ProfileFirstEntry.bracket 6).real.center
    ∃ V Y : ℝ → ℝ → ℝ,
      (∀ c ∈ boxI, IsRegularODE a c J (V c) ∧
        ∀ W, IsRegularODE a c J W → EqOn (V c) W J) ∧
      odeP profileRef t (V profileRef t) ∈ (ProfileFirstEntry.bracket 6).real ∧
      (∀ c ∈ boxI, Y c t = cos t) ∧
      IsProfileSensitivity V Y t ProfileRoot.z.real data.zz.real data.zp.real ∧
      (∀ c ∈ boxI, ∀ r ∈ J, V c r ∈ narrowState.real ∧
        odeP c r (V c r) ∈ Ioo (q - 0.012) (q + 0.012) ∧ odeRHS c r (V c r) ∈ data.ht.real) ∧
      MapsTo (fun c => Y c (t + 1 / 1024)) boxI nextZ.real := by
  have h := test ha
  have ht := (profileTime_mem_iff (i := 0) ha).mpr (by decide)
  rw [profileTime_zero] at h ht
  let x := fun c => c * cos (r0_of a) - 1
  have he := IsProfileEntry.initial (ProfileRoot.initialV ha) (ProfileRoot.initialZ ha)
  have hx := ProfileInterval.dist_le_radius he.reference
  obtain ⟨V, hV⟩ := h.meshBox.exists_initial_step ha hx
  have init (c : ℝ) (hc : c ∈ boxI) := (hV c hc).1.1
  have ode (c : ℝ) (hc : c ∈ boxI) :
      IsIntegralCurveOn (V c) (odeRHS c) (profileCell (r0_of a)) :=
    fun r hr => ((hV c hc).1.2 r hr).2
  obtain ⟨Y, hy, hs⟩ := h.meshBox.exists_sensitivity_bounds (x := x) ha ht hx he.level init ode
    h.sensitivityBox he.sensitivity
  refine ⟨V, Y, hV, ?_, hy, hs, ?_, ?_⟩
  · rw [init profileRef profileRef_mem]
    exact ProfileFirstEntry.initial ha
  · intro c hc r hr
    have hw := h.meshBox.solution_mem_narrow (x := x) ha ht hx he.level init ode
      h.sensitivityBox he.sensitivity h.fieldRange hc hr
    have hv := Metric.ball_subset_closedBall (h.narrow_subset hw)
    obtain ⟨hb, hp⟩ := h.bracket hc hr hv
    refine ⟨narrow_round hw, hp, ?_⟩
    rw [odeRHS_eq_profileH (h.meshBox.pos _ hv) (lt_trans (by norm_num) hb)]
    exact h.fieldRange c hc r hr _ hv _ (Ioo_subset_Icc_self hp)
  · refine (hs.next_entry ?_).2
    refine Subset.trans ?_ (NonemptyInterval.coe_subset_coe.mpr nextZ_round)
    exact ProfileInterval.add_subset Subset.rfl (ProfileInterval.mul_subset
      (singleton_subset_iff.mpr (NonemptyInterval.mem_pure_self _)) Subset.rfl)

end DelaunayDirect.EndRegions.ProfileFirstMesh
