import DelaunayChains.LimitFigure.FuturePeriod
import DelaunayChains.LimitFigure.IncidentSites

namespace DelaunayChains.LimitFigure

open Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {fig : LimitFigureBounds} {s : ℝ} {a b : ℂ × ℝ}

namespace RunTemplates

variable (p : RunTemplates fig)

def forwardSites (l : ℕ) : Set (ℂ × ℝ) :=
  p.levelSites l ∪ p.placeSite l '' p.futureSites

theorem mem_forwardSites_iff (l : ℕ) :
    b ∈ p.forwardSites l ↔ b = (p.T, p.L) ∨ ∃ k ≥ l, b ∈ p.levelSites k := by
  rw [forwardSites, mem_union, p.mem_placeSite_futureSites_iff]
  constructor
  · rintro (hl | ht | ⟨k, hk, hb⟩)
    · exact .inr ⟨l, le_rfl, hl⟩
    · exact .inl ht
    · exact .inr ⟨k, hk.le, hb⟩
  · rintro (ht | ⟨k, hk, hb⟩)
    · exact .inr (.inl ht)
    rcases hk.eq_or_lt with rfl | h
    · exact .inl hb
    · exact .inr (.inr ⟨k, h, hb⟩)

theorem forwardSites_zero : p.forwardSites 0 = p.periodsWithTip := by
  ext b
  simp only [p.mem_forwardSites_iff, periodsWithTip, mem_insert_iff, mem_iUnion,
    Nat.zero_le, true_and]

theorem forwardSites_succ (l : ℕ) :
    p.forwardSites (l + 1) = p.placeSite l '' p.futureSites := by
  ext b
  rw [p.mem_forwardSites_iff, p.mem_placeSite_futureSites_iff]
  rfl

private theorem level_of_forward_contact {l : ℕ} {D : Disk} (hb : b ∈ p.forwardSites l)
    (hd : toPt b.1 ∈ D.closedDisk)
    (hp : b ∈ p.placeSite l '' p.futureSites → 0 < D.power (toPt b.1)) :
    b ∈ p.levelSites l :=
  Or.resolve_right hb fun hf => (hp hf).not_ge ((D.power_nonpos_iff _).mpr hd)

theorem incomingDisk_power_min (l : ℕ) (hs : s ∈ Icc (p.repeatedArg l) p.g) {z : ℂ}
    (hy : z.im ≤ p.E.im) (hp : 0 ≤ ⟪z - p.E, unitDir p.g⟫_ℝ) :
    p.scale l ^ 2 * p.incomingEndPower z ≤ (p.incomingDisk l hs).power (toPt (p.place l z)) ∧
    ((p.incomingDisk l hs).power (toPt (p.place l z)) = p.scale l ^ 2 * p.incomingEndPower z ↔
      s = p.g) := by
  have hg := right_mem_Icc.mpr (p.repeatedArg_lt_g l).le
  cases l with
  | zero =>
    have hm : (p.incomingDisk 0 hs).power (toPt (p.place 0 z)) = p.M.power (p.O + p.R * z) s :=
      p.isRun_M.power_disk toPt hs _
    rw [hm, p.scale_zero, ← p.M_end_power]
    have h := p.M_power_strictAntiOn hy hp
    exact ⟨h.antitoneOn hs hg hs.2, h.injOn.eq_iff hs hg⟩
  | succ l =>
    have hu := p.isRun_U.power_disk (Complex.conjLIE.trans toPt) hs (conj (p.S 1 z))
    rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, starRingEnd_self_apply,
      p.conj_S_one] at hu
    have hplaced : (p.incomingDisk (l + 1) hs).power (toPt (p.place (l + 1) z)) =
        p.scale l ^ 2 * p.U.power (conj p.d + p.κ * z) s :=
      (p.power_placeDisk l (p.UDisk hs) (p.S 1 z)).trans (congrArg (p.scale l ^ 2 * ·) hu)
    have hr := pow_pos (p.scale_pos l) 2
    rw [hplaced, p.scale_succ, mul_pow, mul_assoc, ← p.U_end_power,
      mul_le_mul_iff_right₀ hr, mul_right_inj' hr.ne']
    have h := p.U_power_strictAntiOn hy hp
    exact ⟨h.antitoneOn hs hg hs.2, h.injOn.eq_iff hs hg⟩

end RunTemplates

namespace PeriodEndpointChecks

open RunTemplates

variable (B : PeriodEndpointChecks (stationary fig))
include B

theorem incomingEndPower_futureSites (hb : b ∈ (stationary fig).futureSites) :
    0 < (stationary fig).incomingEndPower b.1 :=
  (B.fanDisk_power_futureSites hb).trans_le
    (switch_power_le_incomingEndPower fig (B.futureSites_bounds hb).2.2.le)

theorem incomingDisk_power_futureSites (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).placeSite l '' (stationary fig).futureSites) :
    0 < ((stationary fig).incomingDisk l hs).power (toPt b.1) := by
  obtain ⟨c, hc, rfl⟩ := hb
  let p := stationary fig
  obtain ⟨_, hy, hp⟩ := B.futureSites_bounds hc
  exact (mul_pos (pow_pos (p.scale_pos l) 2) (B.incomingEndPower_futureSites hc)).trans_le
    (p.incomingDisk_power_min l hs hy.le hp.le).1

theorem incomingDisk_power_later {l k : ℕ} (hlk : l < k)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).levelSites k) :
    0 < ((stationary fig).incomingDisk l hs).power (toPt b.1) :=
  B.incomingDisk_power_futureSites l hs
    (((stationary fig).mem_placeSite_futureSites_iff l).mpr (.inr ⟨k, hlk, hb⟩))

theorem incomingDisk_power_tip (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g) :
    0 < ((stationary fig).incomingDisk l hs).power (toPt (stationary fig).T) :=
  B.incomingDisk_power_futureSites (b := ((stationary fig).T, (stationary fig).L)) l hs
    (((stationary fig).mem_placeSite_futureSites_iff l).mpr (.inl rfl))

theorem incomingDisk_contacts_from_switch_iff (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).forwardSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ s = p.g ∧ b ∈ p.incomingChordSites l s := by
  intro p
  refine ⟨fun hd => ?_,
    fun h => Metric.sphere_subset_closedBall (p.incomingChord_mem_circle l hs h.2)⟩
  have hl := p.level_of_forward_contact hb hd (B.incomingDisk_power_futureSites l hs)
  exact (incomingDisk_contacts_levelSites_iff fig l hs hl).mp hd

theorem incomingDisk_contacts_forward_iff (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).forwardSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ b ∈ p.incomingChordSites l s := by
  intro p
  refine ⟨fun hd => ?_,
    fun hc => Metric.sphere_subset_closedBall (p.incomingChord_mem_circle l hs hc)⟩
  have hi : b ∈ p.incomingSites l ∪ p.levelSites l :=
    Or.imp_right (fun hf =>
      p.level_of_forward_contact hf hd (B.incomingDisk_power_futureSites l hs)) hb
  exact (incomingDisk_contacts_incident_iff fig l hs hi).mp hd

theorem incomingDisk_misses_forward (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).forwardSites l) :
    toPt b.1 ∉ ((stationary fig).incomingDisk l hs).openDisk := by
  intro hd
  have hc := (B.incomingDisk_contacts_forward_iff l hs hb).mp (Metric.ball_subset_closedBall hd)
  exact disjoint_left.mp Metric.sphere_disjoint_ball
    ((stationary fig).incomingChord_mem_circle l hs hc) hd

theorem switchDisk_contacts_forward_iff (l : ℕ)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).forwardSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.switchDisk l).closedDisk ↔ b ∈ p.placeSite l '' p.switchFan.sites := by
  intro p
  constructor
  · intro hd
    have hi : b ∈ p.incomingSites l ∪ p.levelSites l :=
      Or.imp_right (fun hf => p.level_of_forward_contact hf hd (B.switchDisk_power_futureSites l)) hb
    exact (switchDisk_contacts_incident_iff fig l hi).mp hd
  · intro hc
    have hl : b ∈ p.levelSites l := image_mono (s := p.switchFan.sites) subset_union_left hc
    exact (switchDisk_contacts_levelSites_iff fig l hl).mpr hc

theorem switchDisk_misses_forward (l : ℕ)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).forwardSites l) :
    toPt b.1 ∉ ((stationary fig).switchDisk l).openDisk := by
  intro hd
  obtain ⟨c, hc, rfl⟩ := (B.switchDisk_contacts_forward_iff l hb).mp (Metric.ball_subset_closedBall hd)
  let p := stationary fig
  exact disjoint_left.mp Metric.sphere_disjoint_ball (p.switchFan.site_mem_circle hc)
    ((p.mem_placeDisk_openDisk l fanDisk c.1).mp hd)

theorem incoming_fst_eq_forward_iff (l : ℕ) (ha : a ∈ (stationary fig).incomingSites l)
    (hb : b ∈ (stationary fig).forwardSites l) :
    a.1 = b.1 ↔ a = b ∧ b ∈ (stationary fig).incomingChordSites l (stationary fig).g := by
  let p := stationary fig
  refine ⟨fun he => ?_, fun h => congrArg Prod.fst h.1⟩
  obtain ⟨x, hx, hc⟩ := (p.mem_incomingSites_iff l).mp ha
  have hd := p.incomingChord_mem_circle l hx hc
  rw [he] at hd
  obtain ⟨ht, hj⟩ := (B.incomingDisk_contacts_from_switch_iff l hx hb).mp
    (Metric.sphere_subset_closedBall hd)
  exact ⟨p.injOn_fst_incomingSites l ha (p.incomingChordSites_subset l hx hj) he, ht ▸ hj⟩

theorem incoming_positions_inter_forwardSites (l : ℕ) :
    let p := stationary fig
    (toPt ∘ Prod.fst) '' p.incomingSites l ∩ (toPt ∘ Prod.fst) '' p.forwardSites l =
      {toPt (p.place l p.E), toPt (p.place l p.Bf)} := by
  intro p
  refine Eq.trans ?_ (incoming_positions_inter_levelSites fig l)
  refine Subset.antisymm ?_ (inter_subset_inter_right _ (image_mono subset_union_left))
  rintro _ ⟨ha, b, hb, rfl⟩
  refine ⟨ha, ?_⟩
  obtain ⟨a, ha, he⟩ := ha
  have hc := ((B.incoming_fst_eq_forward_iff l ha hb).mp (toPt.injective he)).2
  exact mem_image_of_mem _ (p.incomingChordSites_end_subset_levelSites l hc)

theorem level_fst_eq_forward_succ_iff (l : ℕ) (ha : a ∈ (stationary fig).levelSites l)
    (hb : b ∈ (stationary fig).forwardSites (l + 1)) :
    let p := stationary fig
    a.1 = b.1 ↔ a = b ∧ b ∈ p.incomingChordSites (l + 1) p.g := by
  intro p
  have h : a ∈ p.placeSite l '' p.switchFan.sites ∪ p.incomingSites (l + 1) := by
    rw [levelSites, periodSites, image_union] at ha
    exact ha
  rcases h with hf | hu
  · refine ⟨fun he => ?_, fun h => congrArg Prod.fst h.1⟩
    have hd := (switchDisk_contacts_levelSites_iff fig l ha).mpr hf
    rw [he, ← Disk.power_nonpos_iff] at hd
    rw [p.forwardSites_succ] at hb
    exact ((B.switchDisk_power_futureSites l hb).not_ge hd).elim
  · exact B.incoming_fst_eq_forward_iff (l + 1) hu hb

theorem injOn_fst_periodsWithTip : InjOn Prod.fst (stationary fig).periodsWithTip := by
  let p := stationary fig
  have ordered {l k : ℕ} {a b : ℂ × ℝ} (hlk : l ≤ k) (ha : a ∈ p.levelSites l)
      (hb : b ∈ p.levelSites k) (he : a.1 = b.1) : a = b := by
    rcases hlk.eq_or_lt with rfl | h
    · exact injOn_fst_levelSites fig _ ha hb he
    have hf := (p.mem_forwardSites_iff (l + 1)).mpr (.inr ⟨k, h, hb⟩)
    exact ((B.level_fst_eq_forward_succ_iff l ha hf).mp he).1
  intro a ha b hb he
  rw [periodsWithTip, mem_insert_iff, mem_iUnion] at ha hb
  rcases ha with rfl | ⟨l, hl⟩ <;> rcases hb with rfl | ⟨k, hk⟩
  · rfl
  · exact (B.levelSites_ne_T hk he.symm).elim
  · exact (B.levelSites_ne_T hl he).elim
  · exact (le_total l k).elim (fun h => ordered h hl hk he)
      (fun h => (ordered h hk hl he.symm).symm)

theorem injOn_fst_armSites : InjOn Prod.fst (stationary fig).armSites := by
  let p := stationary fig
  have join {a b : ℂ × ℝ} (ha : a ∈ p.MSites) (hb : b ∈ p.periodsWithTip)
      (he : a.1 = b.1) : a = b := by
    rw [← p.forwardSites_zero] at hb
    exact ((B.incoming_fst_eq_forward_iff 0 ha hb).mp he).1
  rintro a (ha | ha) b (hb | hb) he
  exacts [p.injOn_fst_MSites ha hb he, join ha hb he, (join hb ha he.symm).symm,
    B.injOn_fst_periodsWithTip ha hb he]

end PeriodEndpointChecks

end

end DelaunayChains.LimitFigure
