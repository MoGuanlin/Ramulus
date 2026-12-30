import DelaunayDirect.EndRegions.ProfileFirstPass
import DelaunayDirect.EndRegions.ProfileRatRow

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstRow

open DirectModel Real Set ProfileRatInterval ProfileFirstMesh ProfileFirstPass

variable {a : ℝ}

def vc : ℕ → ProfileRatInterval
  | 0 => ProfileRoot.v
  | 1 => ball (-625433640240073024403831031558375105728626977473) 161 567322145 183
  | 2 => ball 1000047618714619316039737091249157340606700629537 161 138506607 177
  | 3 => ball (-889588680300863408463032627016864728267287525645) 160 376400709 174
  | 4 => ball 578512156196763463594710197794382141076768216965 158 582022261 170
  | 5 => ball (-239585140749314088978492147810370833693089698881) 155 240225487 164
  | 6 => ball 229008136448123604743159553359725974430162684961 153 413035299 160
  | 7 => ball (-962289614727201347463348975901182350978434973317) 153 365082479 155
  | 8 => ball 1080063557015947028115881588811349480050024953561 151 658592343 151
  | 9 => ball (-1272927661527952688861535401942576633338150824775) 149 301633739 145
  | 10 => ball 48674303392672504673108420165922272944370755309 142 140222209 139
  | 11 => ball (-245421320675106162872665618780800035034344818413) 142 352162471 135
  | 12 => ball 1267662598607638602169956409962301313538216890965 142 216877675 129
  | 13 => ball (-834994195690429038612992830493897889106449908027) 139 1073517845 126
  | 14 => ball 401260494177904149417529541125229489771606479433 133 65673314332311552 0
  | _ => NonemptyInterval.pure 0

def vp := ball (-312229146360547091379794387248338674394436535491) 160 735692951 41

def vpp := ball 249362720131943506574432276309320963023943031883 158 411161797 37

def nextV := ball 855752443211059399373396701813130030772925839421 163 244652175 112

def statePoly := ball 856971137914191939889725542613611646369453169717 163 459855759 42
def slopePoly := ball (-624458301653459447382428250027363945216930743649) 161 367840607 40

def row : ProfileRowData where
  v := ProfileRoot.v.real
  mesh := data.real
  p := fun i => (ProfileFirstEntry.bracket i).real
  pt := pt
  vc := fun i => (vc i).real
  vm := vm.real
  vp := vp.real
  vpp := vpp.real

lemma row_vc : row.vc = fun i => (vc i).real := rfl

theorem stateCheck : EvalCheck vc 14 statePoly data.zz vm := by decide +kernel

theorem slopeCheck : EvalCheck (dc vc) 13 slopePoly data.zp vp := by decide +kernel

theorem boundsCheck : BoundsCheck data.a data.b (bracket 6) vm vp vpp := by decide +kernel

theorem state_round : ProfileInterval.horner row.vc profileDH 14 +
    ProfileInterval.mul profileLevelOffsets row.mesh.zz ≤ row.vm := by
  rw [row_vc]
  exact stateCheck.corrected

theorem slope_round : ProfileInterval.horner (ProfileInterval.dc row.vc) profileDH 13 +
    ProfileInterval.mul profileLevelOffsets row.mesh.zp ≤ row.vp := by
  rw [row_vc]
  exact slopeCheck.slope

theorem nextV_round :
    ProfileInterval.horner row.vc (NonemptyInterval.pure (1 / 1024)) 14 ≤ nextV.real := by
  rw [row_vc]
  exact nextV_le (vc := vc) (n := 14) (by decide +kernel)

theorem width : nextV.real.radius < 1 / 10 ^ 17 :=
  radius_lt (by decide +kernel)

def Round (t : ℝ) : Prop :=
  ∀ i ≤ 14, profileCellTaylorRanges t row.v (row.p 6) row.narrow (pt 3) i ⊆ row.coeff i

theorem round_iff (t : ℝ) :
    Round t ↔
      (∀ i, 1 ≤ i → i ≤ 13 → profileTaylorCall {t} row.v (row.p 6) i ⊆ row.coeff i) ∧
      profileTaylorCall (profileCell t) row.narrow (pt 3) 14 ⊆ row.coeff 14 :=
  profileCellTaylorRanges_subset_iff (C := row.coeff) (V := row.v) Subset.rfl

theorem test (ha : IsCosineRoot a) (hr : Round (profileTime a 0)) :
    IsProfileRowTest (profileTime a 0) row nextV.real nextZ.real := by
  obtain ⟨he, hv, hd, h₂, hg, hgg⟩ := boundsCheck.bounds
  exact ⟨⟨ProfileFirstEntry.A.real, ProfileFirstEntry.B.real,
      fun i => (ProfileFirstEntry.splitValue i).real, ProfileFirstEntry.isolation ha⟩,
    ProfileFirstEntry.entryWidth, ProfileFirstMesh.test ha, start, first, tightened, hr,
    state_round, slope_round, last, domain, he, hv, hd, h₂, hg, hgg,
    nextV_round, nextZ_round, width⟩

theorem test_iff (ha : IsCosineRoot a) :
    IsProfileRowTest (profileTime a 0) row nextV.real nextZ.real ↔ Round (profileTime a 0) :=
  ⟨fun h => h.round, test ha⟩

theorem exists_step (ha : IsCosineRoot a) (hr : Round (profileTime a 0)) :
    let t := r0_of a
    let s := profileTime a 1
    ∃ V Y : ℝ → ℝ → ℝ, (∀ c ∈ boxI, V c t = c * cos t - 1) ∧
      (∀ c ∈ boxI, Y c t = cos t) ∧
      IsProfileRow V Y t row.coeff data.real.z data.real.zz data.real.zp vpp.real (pt 6) ∧
      IsProfileEntry (fun c => V c s) (fun c => Y c s) nextV.real nextZ.real ∧
      dist (V profileRef s) nextV.real.center < 1 / 10 ^ 17 := by
  have h := test ha hr
  have ht := (profileTime_mem_iff (i := 0) ha).mpr (by decide)
  rw [profileTime_zero] at h ht
  have hs : profileTime a 1 = r0_of a + 1 / 1024 := by simp [profileTime]
  dsimp only
  rw [hs]
  exact h.exists_step ha ht
    (IsProfileEntry.initial (ProfileRoot.initialV ha) (ProfileRoot.initialZ ha))

end DelaunayDirect.EndRegions.ProfileFirstRow
