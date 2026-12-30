import DelaunayDirect.EndRegions.ProfileFirstMesh
import DelaunayDirect.EndRegions.ProfileRatPass

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileFirstPass

open DirectModel Set ProfileRatInterval ProfileFirstMesh

variable {a c r : ℝ}

def bracket : ℕ → ProfileRatInterval
  | 0 => data.pt
  | 1 => ball 864377413686497412389685952731273174967709457993 160 798034843 40
  | 2 => ball 864643648039649410795472398828164935834166222409 160 298871189 39
  | 3 => ball 864643648039649410795472398828164935834166222409 160 597742379 40
  | 4 => ball 864645379610338011851745956015680485375961587273 160 73554583 37
  | 5 => ball 864645353899745503382010684373792421903396625993 160 588323397 40
  | _ => ball 864645354415485965746558043060469561292170321481 160 588322073 40

def residual : ℕ → ProfileRatInterval
  | 0 => ball 677818366974556880909173702285964935323002685 158 1040938193 39
  | 1 => ball (-470520755599661079274625033011256793167094703) 159 32442221 34
  | 2 => ball (-412110144708055705152727224487383679242755) 156 259715773 37
  | 3 => ball (-2995796757198672098673612318992846321289501) 159 63628479 35
  | 4 => ball 44490717073887622897048039597229293515283 159 1018060967 39
  | _ => ball (-893496678058134136823429582457620826675) 159 254515243 37

def curvature : ℕ → ProfileRatInterval
  | 0 => ball 7701319361 31 131191457 27
  | 1 => ball 7534732175 31 565487757 33
  | 2 => ball 7540913517 31 884778953 34
  | 3 => ball 15081815499 32 881396989 34
  | 4 => ball 7540940217 31 869902217 34
  | _ => ball 3770469739 30 869762113 34

def vm := ball 856971162753301910185762884642050641174439118781 163 919742083 43

theorem firstCheck : data.PassCheck narrowState bracket residual curvature := by
  decide +kernel

theorem lastCheck : data.PassCheck vm (fun i => bracket (3 + i))
    (fun i => residual (3 + i)) (fun i => curvature (3 + i)) := by
  decide +kernel

def pt (i : ℕ) := (bracket i).real

def tube := profileNarrowTube ProfileRoot.v.real.center ProfileRoot.v.real.radius
  data.ht.real ProfileRoot.z.real

theorem start : pt 0 = data.real.pt := rfl

theorem first : IsProfileNewtonPass data.real tube pt :=
  firstCheck.pass narrow_round

theorem tightened :
    let q := (ProfileFirstEntry.bracket 6).real.center
    (pt 3 : Set ℝ) ⊆ Icc (q - 0.012) (q + 0.012) :=
  inside_nominal (R := ProfileFirstEntry.bracket 6) (P := bracket 3) (by decide +kernel)

theorem last : IsProfileNewtonPass data.real vm.real (fun i => pt (3 + i)) :=
  lastCheck.pass Subset.rfl

theorem domain : 0 < (pt 6).fst ∧ (pt 6).snd < 1 :=
  inside_unit (P := bracket 6) (by decide +kernel)

theorem coeffs_subset (ha : IsCosineRoot a) :
    let t := profileTime a 0
    let v := ProfileRoot.v.real
    let p := (ProfileFirstEntry.bracket 6).real
    ∀ i ≤ 14, profileCellCoeffs t v tube (pt 3) i ⊆
      profileCellTaylorRanges t v p tube (pt 3) i := by
  have he := ProfileFirstEntry.isolation ha
  have ht := (profileTime_mem_iff (i := 0) ha).mpr (by decide)
  rw [ProfileInterval.coe_closedBall ProfileRoot.v.real] at he
  have h := (test ha).coeffs_subset (L := fun i => (ProfileFirstEntry.bracket i).real.fst)
    (U := fun i => (ProfileFirstEntry.bracket i).real.snd) (Q := ↑(pt 3))
    he ha ht ProfileFirstEntry.entryWidth tightened
  rw [← ProfileInterval.coe_closedBall ProfileRoot.v.real] at h
  exact h

theorem coord {V : ℝ → ℝ} (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (hV : IsRegularODE a c (profileCell (r0_of a)) V) (hr : r ∈ profileCell (r0_of a)) :
    (∀ i ≤ 3, odeP c r (V r) ∈ pt i) ∧
    (V r ∈ vm.real → ∀ i ≤ 3, odeP c r (V r) ∈ pt (3 + i)) := by
  have hm := test ha
  rw [profileTime_zero] at hm
  obtain ⟨W, _, hw, _, _, _, hmem, _⟩ := exists_solution ha
  obtain ⟨hv, hp, _⟩ := hmem c hc r hr
  rw [(hw c hc).2 V hV hr] at hv hp
  have hv₀ := (hV.2 r hr).1
  have h₀ : odeP c r (V r) ∈ pt 0 := hm.coord (Ioo_subset_Icc_self hp)
  have h₁ := (firstCheck.pass Subset.rfl).mem hm hc hr hv hv₀ h₀
  exact ⟨h₁, fun hv' => last.mem hm hc hr hv' hv₀ (h₁ 3 le_rfl)⟩

end DelaunayDirect.EndRegions.ProfileFirstPass
