import DelaunayDirect.EndRegions.ProfileRatIsolation
import DelaunayDirect.EndRegions.ProfileRatPass
import DelaunayDirect.EndRegions.ProfileRatTaylor

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel NonemptyInterval ProfileRatInterval Real Set

structure ProfileRatEntry where
  v : ProfileRatInterval
  cosine : ProfileRatInterval
  sine : ProfileRatInterval
  a : ProfileRatInterval
  b : ProfileRatInterval
  left : ProfileRatInterval
  right : ProfileRatInterval
  splitValue : ℕ → ProfileRatInterval
  halvings : ℕ
  p : ℕ → ProfileRatInterval
  residual : ℕ → ProfileRatInterval
  curvature : ℕ → ProfileRatInterval

namespace ProfileRatEntry

abbrev Check (E : ProfileRatEntry) (i : ℕ) : Prop :=
  TrigCheck (ProfileRowTime.entry i) E.cosine E.sine False ∧
  mul ProfileRoot.cs E.cosine ≤ E.a ∧ mul ProfileRoot.cs E.sine ≤ E.b ∧
  0 < E.v.fst ∧ 1 < E.b.fst ∧
  BisectionCheck E.v E.a E.b E.left E.right E.splitValue E.halvings (E.p 0) ∧
  (∀ j < 6, NewtonCheck E.v E.a E.b (E.p j) (E.residual j) (E.curvature j) (E.p (j + 1))) ∧
  (E.p 6).snd - (E.p 6).fst ≤ 0.024

variable {E : ProfileRatEntry} {a : ℝ} {i : ℕ}

theorem Check.isolate (h : E.Check i) (ha : IsCosineRoot a) (hi : i < 1238) :
    IsProfileEntryIsolation (profileTime a i) E.v.real E.a.real E.b.real
      (fun j => (E.splitValue j).real) (fun j => (E.p j).real.fst) (fun j => (E.p j).real.snd) := by
  obtain ⟨ht, hc, hs, hv, hb, hbis, steps, _⟩ := h
  obtain ⟨hc', hs'⟩ := ProfileRowTime.entry_products ha hi ht hc hs
  exact hbis.isolate (R := E.p) rfl hc' hs' hv hb (fun j hj => ⟨_, _, (steps j hj).test⟩)

theorem Check.width (h : E.Check i) : (E.p 6).real.snd - (E.p 6).real.fst ≤ 0.024 := by
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := h
  simpa only [real, Rat.cast_sub, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hw

end ProfileRatEntry

structure ProfileRatRow where
  entry : ProfileRatEntry
  mesh : ProfileRatMesh
  narrowState : ProfileRatInterval
  pt : ℕ → ProfileRatInterval
  residual : ℕ → ProfileRatInterval
  curvature : ℕ → ProfileRatInterval
  vc : ProfileRatSeries
  statePoly : ProfileRatInterval
  slopePoly : ProfileRatInterval
  vm : ProfileRatInterval
  vp : ProfileRatInterval
  vpp : ProfileRatInterval

namespace ProfileRatRow

def real (R : ProfileRatRow) : ProfileRowData where
  v := R.entry.v.real
  mesh := R.mesh.real
  p := fun j => (R.entry.p j).real
  pt := fun j => (R.pt j).real
  vc := fun j => (R.vc j).real
  vm := R.vm.real
  vp := R.vp.real
  vpp := R.vpp.real

abbrev NarrowCheck (R : ProfileRatRow) : Prop :=
  R.pt 0 = R.mesh.pt ∧ narrow R.entry.v R.mesh.ht R.mesh.z ≤ R.narrowState ∧
  R.mesh.PassCheck R.narrowState R.pt R.residual R.curvature ∧
  ((R.entry.p 6).mid - 0.012 ≤ (R.pt 3).fst ∧ (R.pt 3).snd ≤ (R.entry.p 6).mid + 0.012)

def entryCoeffs (R : ProfileRatRow) (bits : ℕ) :=
  ProfileRatSeries.coefficients bits R.entry.cosine R.entry.sine R.entry.v (R.entry.p 6)

def tubeCoeffs (R : ProfileRatRow) (bits : ℕ) :=
  ProfileRatSeries.coefficients bits R.mesh.cosine R.mesh.sine R.narrowState (R.pt 3)

abbrev GuardCheck (R : ProfileRatRow) (bits : ℕ) : Prop :=
  ProfileRatSeries.Guard bits R.entry.v (refProduct bits R.entry.sine) (R.entry.p 6) ∧
  ProfileRatSeries.Guard bits R.narrowState (refProduct bits R.mesh.sine) (R.pt 3)

abbrev CoeffCheck (R : ProfileRatRow) (bits : ℕ) : Prop :=
  (∀ k < 14, R.entryCoeffs bits k ≤ R.vc k) ∧ R.tubeCoeffs bits 14 ≤ R.vc 14

def withHull (R : ProfileRatRow) (bits : ℕ) : ProfileRatRow :=
  { R with vc := fun k =>
      if k < 14 then R.vc k ⊔ R.entryCoeffs bits k
      else if k = 14 then R.vc k ⊔ R.tubeCoeffs bits 14 else R.vc k }

variable {R : ProfileRatRow} {a : ℝ} {bits i : ℕ} {v' z' : ProfileRatInterval}

theorem vc_le_withHull (R : ProfileRatRow) (bits k : ℕ) : R.vc k ≤ (R.withHull bits).vc k := by
  simp only [withHull]
  split
  · exact le_sup_left
  split
  · exact le_sup_left
  · exact le_rfl

theorem withHull_coeffCheck (R : ProfileRatRow) (bits : ℕ) : (R.withHull bits).CoeffCheck bits := by
  have he : (R.withHull bits).entryCoeffs bits = R.entryCoeffs bits := rfl
  have ht : (R.withHull bits).tubeCoeffs bits = R.tubeCoeffs bits := rfl
  rw [CoeffCheck, he, ht]
  constructor
  · intro k hk
    simp only [withHull, ite_eq_left hk]
    exact le_sup_right
  · simp only [withHull, ite_eq_right (lt_irrefl 14), ↓reduceIte]
    exact le_sup_right

theorem CoeffCheck.withHull_eq (h : R.CoeffCheck bits) : R.withHull bits = R := by
  have he : (R.withHull bits).vc = R.vc := by
    funext k
    simp only [withHull]
    split
    · exact sup_eq_left.mpr (h.1 k ‹k < 14›)
    split
    · subst k
      exact sup_eq_left.mpr h.2
    · rfl
  change { R with vc := (R.withHull bits).vc } = R
  rw [he]

private theorem splice {E T C : ProfileRatSeries} {A B : ℕ → Set ℝ}
    (he : E.Encloses A 14) (ht : T.Encloses B 14)
    (hl : ∀ k < 14, E k ≤ C k) (hu : T 14 ≤ C 14) :
    C.Encloses (profileTaylorSplice A B) 14 := by
  intro k hk
  rcases hk.eq_or_lt with rfl | hlt
  · exact (ht 14 le_rfl).trans (coe_subset_coe.mpr (real_mono hu))
  · rw [profileTaylorSplice, ite_eq_left hlt]
    exact (he k hlt.le).trans (coe_subset_coe.mpr (real_mono (hl k hlt)))

theorem CoeffCheck.round (h : R.CoeffCheck bits) (hg : R.GuardCheck bits)
    (ht : TrigCheck (ProfileRowTime.entry i) R.entry.cosine R.entry.sine False)
    (hm : IsProfileMeshTest (profileTime a i) R.real.v.center R.real.v.radius
      (R.real.p 6).center R.real.mesh)
    (hn : R.real.narrow ⊆ (R.narrowState.real : Set ℝ)) (ha : IsCosineRoot a) (hi : i < 1238) :
    ∀ k ≤ 14, profileCellTaylorRanges (profileTime a i) R.real.v (R.real.p 6)
      R.real.narrow (R.real.pt 3) k ⊆ R.real.coeff k := by
  obtain ⟨hc, hs⟩ := ProfileRowTime.entry_trig ha hi ht
  have he := hg.1.call (J := {profileTime a i}) (co := R.entry.cosine)
    (by rw [image_singleton]; exact singleton_subset_iff.mpr hc)
    (by rw [image_singleton]; exact singleton_subset_iff.mpr hs) Subset.rfl Subset.rfl
  have hw := hg.2.call (co := R.mesh.cosine) hm.trig.cosine hm.trig.sine hn Subset.rfl
  exact splice (E := R.entryCoeffs bits) (T := R.tubeCoeffs bits) (C := R.vc) he hw h.1 h.2

abbrev OutputCheck (R : ProfileRatRow) (v' z' : ProfileRatInterval) : Prop :=
  EvalCheck R.vc 14 R.statePoly R.mesh.zz R.vm ∧
  EvalCheck (dc R.vc) 13 R.slopePoly R.mesh.zp R.vp ∧
  R.mesh.PassCheck R.vm (fun j => R.pt (3 + j))
    (fun j => R.residual (3 + j)) (fun j => R.curvature (3 + j)) ∧
  (0 < (R.pt 6).fst ∧ (R.pt 6).snd < 1) ∧
  BoundsCheck R.mesh.a R.mesh.b (R.pt 6) R.vm R.vp R.vpp ∧
  horner R.vc (pure (1 / 1024)) 14 ≤ v' ∧
  R.mesh.z + mul (pure (1 / 1024)) R.mesh.zp ≤ z' ∧
  (v'.snd - v'.fst) / 2 < 1 / 10 ^ 17

def Check (R : ProfileRatRow) (i bits : ℕ) (v' z' : ProfileRatInterval) : Prop :=
  R.entry.Check i ∧ R.mesh.Check i R.entry.v (R.entry.p 6) ∧ R.NarrowCheck ∧
  R.GuardCheck bits ∧ R.CoeffCheck bits ∧ R.OutputCheck v' z'

instance (R : ProfileRatRow) (i bits : ℕ) (v' z' : ProfileRatInterval) :
    Decidable (R.Check i bits v' z') := by
  unfold Check
  letI : Decidable (R.entry.Check i) := inferInstance
  letI : Decidable (R.mesh.Check i R.entry.v (R.entry.p 6)) := inferInstance
  letI : Decidable (R.OutputCheck v' z') := inferInstance
  infer_instance

theorem check_withHull (he : R.entry.Check i) (hm : R.mesh.Check i R.entry.v (R.entry.p 6))
    (hn : R.NarrowCheck) (hg : R.GuardCheck bits)
    (ho : (R.withHull bits).OutputCheck v' z') :
    (R.withHull bits).Check i bits v' z' := by
  refine ⟨?_, ?_, ?_, ?_, R.withHull_coeffCheck bits, ho⟩
  · simpa only [withHull] using he
  · simpa only [withHull] using hm
  · simpa only [withHull, NarrowCheck] using hn
  · simpa only [withHull, GuardCheck] using hg

theorem Check.test (h : R.Check i bits v' z') (ha : IsCosineRoot a) (hi : i < 1238) :
    IsProfileRowTest (profileTime a i) R.real v'.real z'.real := by
  obtain ⟨he, hm, ⟨h₀, hn, h₁, ht⟩, hg, hc, hv, hd, h₂, hp, hb, hV, hZ, hw⟩ := h
  have mesh := hm.test ha hi
  have narrowState := narrow_subset hn
  obtain ⟨heq, hlo, hbd, hsecond, hs, hss⟩ := hb.bounds
  have hvc : R.real.vc = fun k => (R.vc k).real := rfl
  refine ⟨⟨R.entry.a.real, R.entry.b.real, fun j => (R.entry.splitValue j).real,
      he.isolate ha hi⟩, he.width, mesh, congrArg ProfileRatInterval.real h₀,
    h₁.pass narrowState, inside_nominal ht, hc.round hg he.1 mesh narrowState ha hi,
    ?_, ?_, h₂.pass Subset.rfl, inside_unit hp, heq, hlo, hbd, hsecond, hs,
    hss, ?_, nextZ_le hZ, radius_lt hw⟩
  · rw [hvc]
    exact hv.corrected
  · rw [hvc]
    exact hd.slope
  · rw [hvc]
    exact nextV_le hV

abbrev TableCheck (rows : ℕ → ProfileRatRow) (n bits : ℕ) : Prop :=
  n ≤ 1238 ∧ ProfileRoot.v ≤ (rows 0).entry.v ∧ ProfileRoot.z ≤ (rows 0).mesh.z ∧
  ∀ i < n, (rows i).Check i bits (rows (i + 1)).entry.v (rows (i + 1)).mesh.z

theorem TableCheck.test {rows : ℕ → ProfileRatRow} {n : ℕ}
    (h : TableCheck rows n bits) (ha : IsCosineRoot a) :
    IsProfileTableTest a n (fun j => (rows j).real) := by
  obtain ⟨hn, hv, hz, steps⟩ := h
  exact IsProfileTableTest.of_root ha (real_mono hv) (real_mono hz)
    (fun j hj => (steps j hj).test ha (hj.trans_le hn))

end ProfileRatRow
end DelaunayDirect.EndRegions
