import DelaunayChains.LimitFigure.IncomingPower
import DelaunayChains.LimitFigure.RepeatedRuns

namespace DelaunayChains.LimitFigure

open Set

noncomputable section

theorem IsLabeledChord.mem_circle {D : Disk} {a b c : ℂ × ℝ}
    (h : IsLabeledChord D a b) (hc : c ∈ ({a, b} : Set (ℂ × ℝ))) :
    toPt c.1 ∈ D.circle := by
  rw [mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · exact h.left_mem
  · exact h.right_mem

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) {s : ℝ} {a b : ℂ × ℝ}

def incomingDisk : (l : ℕ) → s ∈ Icc (p.repeatedArg l) p.g → Disk
  | 0, hs => p.MDisk hs
  | l + 1, hs => p.placedUDisk l hs

def incomingChordSites : ℕ → ℝ → Set (ℂ × ℝ)
  | 0, x => {(p.M.A x, p.M.FA x), (p.M.Y x, p.M.FY x)}
  | l + 1, x => {p.placeSite l (p.AU x, p.U.FA x), p.placeSite l (p.YU x, p.U.FY x)}

theorem incomingChordSites_subset (l : ℕ) (hs : s ∈ Icc (p.repeatedArg l) p.g) :
    p.incomingChordSites l s ⊆ p.incomingSites l := by
  cases l with
  | zero => exact pair_subset (.inl ⟨s, hs, rfl⟩) (.inr ⟨s, hs, rfl⟩)
  | succ l =>
    exact pair_subset (mem_image_of_mem _ (.inl ⟨s, hs, rfl⟩))
      (mem_image_of_mem _ (.inr ⟨s, hs, rfl⟩))

theorem mem_incomingSites_iff (l : ℕ) :
    a ∈ p.incomingSites l ↔ ∃ x ∈ Icc (p.repeatedArg l) p.g, a ∈ p.incomingChordSites l x := by
  refine ⟨fun ha => ?_, fun ⟨_, hx, hc⟩ => p.incomingChordSites_subset l hx hc⟩
  cases l with
  | zero =>
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, hx, .inl rfl⟩
    · exact ⟨x, hx, .inr rfl⟩
  | succ l =>
    obtain ⟨c, hc, rfl⟩ := ha
    rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, hx, .inl rfl⟩
    · exact ⟨x, hx, .inr rfl⟩

theorem incomingChord_mem_circle (l : ℕ) (hs : s ∈ Icc (p.repeatedArg l) p.g)
    (ha : a ∈ p.incomingChordSites l s) : toPt a.1 ∈ (p.incomingDisk l hs).circle := by
  cases l with
  | zero => exact (p.M_chord hs).mem_circle ha
  | succ l => exact (p.placedU_chord l hs).mem_circle ha

theorem incomingChordSites_end (l : ℕ) :
    p.incomingChordSites l p.g =
      {p.placeSite l (p.E, 0), p.placeSite l (p.Bf, p.switchLabel (p.g - p.q))} := by
  cases l with
  | zero => rw [incomingChordSites, p.M_join.1, p.M_join.2]
  | succ l => rw [incomingChordSites, (p.U_join l).1, (p.U_join l).2]

theorem incomingChordSites_end_subset_levelSites (l : ℕ) :
    p.incomingChordSites l p.g ⊆ p.levelSites l := by
  rw [p.incomingChordSites_end]
  obtain ⟨hE, hB⟩ := p.switchFan.spoke_sites (left_mem_Icc.mpr p.switch_arc_order.1.le)
  exact pair_subset (mem_image_of_mem _ (.inl hE)) (mem_image_of_mem _ (.inl hB))

theorem placedUDisk_contacts_iff (l : ℕ) (hs : s ∈ Icc p.j p.g)
    (hb : b ∈ p.placeSite l '' p.USites) :
    toPt b.1 ∈ (p.placedUDisk l hs).closedDisk ↔
      b = p.placeSite l (p.AU s, p.U.FA s) ∨ b = p.placeSite l (p.YU s, p.U.FY s) := by
  obtain ⟨c, hc, rfl⟩ := hb
  rw [(p.placeSite_injective l).eq_iff, (p.placeSite_injective l).eq_iff]
  exact (p.mem_placeDisk_closedDisk l (p.UDisk hs) c.1).trans (p.UDisk_contacts_iff hs hc)

theorem incomingDisk_contacts_iff (l : ℕ) (hs : s ∈ Icc (p.repeatedArg l) p.g)
    (hb : b ∈ p.incomingSites l) :
    toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ b ∈ p.incomingChordSites l s := by
  cases l with
  | zero => exact p.MDisk_contacts_iff hs hb
  | succ l => exact p.placedUDisk_contacts_iff l hs hb

variable (fig : LimitFigureBounds)

theorem incomingDisk_contacts_levelSites_iff (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).levelSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ s = p.g ∧ b ∈ p.incomingChordSites l s := by
  intro p
  have h : toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ s = p.g ∧
      (b = p.placeSite l (p.E, 0) ∨ b = p.placeSite l (p.Bf, p.switchLabel (p.g - p.q))) := by
    cases l with
    | zero => exact MDisk_contacts_levelZero_iff fig hs hb
    | succ l => exact placedUDisk_contacts_nextLevel_iff fig l hs hb
  refine h.trans (and_congr_right fun he => ?_)
  rw [he, p.incomingChordSites_end, mem_insert_iff, mem_singleton_iff]

theorem incomingDisk_contacts_incident_iff (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).levelSites l) :
    let p := stationary fig
    toPt b.1 ∈ (p.incomingDisk l hs).closedDisk ↔ b ∈ p.incomingChordSites l s := by
  intro p
  rcases hb with hr | hl
  · exact p.incomingDisk_contacts_iff l hs hr
  · exact ⟨fun hd => ((incomingDisk_contacts_levelSites_iff fig l hs hl).mp hd).2,
      fun hc => Metric.sphere_subset_closedBall (p.incomingChord_mem_circle l hs hc)⟩

theorem incomingDisk_misses_incident (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (hb : b ∈ (stationary fig).incomingSites l ∪ (stationary fig).levelSites l) :
    toPt b.1 ∉ ((stationary fig).incomingDisk l hs).openDisk := by
  intro hd
  have hc := (incomingDisk_contacts_incident_iff fig l hs hb).mp (Metric.ball_subset_closedBall hd)
  exact disjoint_left.mp Metric.sphere_disjoint_ball
    ((stationary fig).incomingChord_mem_circle l hs hc) hd

theorem incoming_fst_eq_iff (l : ℕ)
    (hs : s ∈ Icc ((stationary fig).repeatedArg l) (stationary fig).g)
    (ha : a ∈ (stationary fig).incomingChordSites l s) (hb : b ∈ (stationary fig).levelSites l) :
    a.1 = b.1 ↔ s = (stationary fig).g ∧ a = b := by
  let p := stationary fig
  refine ⟨fun he => ?_, fun h => congrArg Prod.fst h.2⟩
  have hd := p.incomingChord_mem_circle l hs ha
  rw [he] at hd
  obtain ⟨ht, hc⟩ := (incomingDisk_contacts_levelSites_iff fig l hs hb).mp
    (Metric.sphere_subset_closedBall hd)
  have hsub := p.incomingChordSites_subset l hs
  exact ⟨ht, p.injOn_fst_incomingSites l (hsub ha) (hsub hc) he⟩

theorem incomingSites_inter_levelSites (l : ℕ) :
    let p := stationary fig
    p.incomingSites l ∩ p.levelSites l =
      {p.placeSite l (p.E, 0), p.placeSite l (p.Bf, p.switchLabel (p.g - p.q))} := by
  intro p
  rw [← p.incomingChordSites_end]
  refine Subset.antisymm ?_ (subset_inter
    (p.incomingChordSites_subset l (right_mem_Icc.mpr (p.repeatedArg_lt_g l).le))
    (p.incomingChordSites_end_subset_levelSites l))
  rintro a ⟨ha, hl⟩
  obtain ⟨x, hx, hc⟩ := (p.mem_incomingSites_iff l).mp ha
  have ht := ((incoming_fst_eq_iff fig l hx hc hl).mp rfl).1
  rwa [ht] at hc

theorem injOn_fst_incoming_union_levelSites (l : ℕ) :
    let p := stationary fig
    InjOn Prod.fst (p.incomingSites l ∪ p.levelSites l) := by
  intro p
  have join {a b : ℂ × ℝ} (ha : a ∈ p.incomingSites l) (hb : b ∈ p.levelSites l)
      (he : a.1 = b.1) : a = b := by
    obtain ⟨x, hx, hc⟩ := (p.mem_incomingSites_iff l).mp ha
    exact ((incoming_fst_eq_iff fig l hx hc hb).mp he).2
  rintro a (ha | ha) b (hb | hb) he
  exacts [p.injOn_fst_incomingSites l ha hb he, join ha hb he,
    (join hb ha he.symm).symm, injOn_fst_levelSites fig l ha hb he]

theorem incoming_positions_inter_levelSites (l : ℕ) :
    let p := stationary fig
    (toPt ∘ Prod.fst) '' p.incomingSites l ∩ (toPt ∘ Prod.fst) '' p.levelSites l =
      {toPt (p.place l p.E), toPt (p.place l p.Bf)} := by
  intro p
  have hinj := toPt.injective.comp_injOn (injOn_fst_incoming_union_levelSites fig l)
  have hinter := incomingSites_inter_levelSites fig l
  rw [← hinj.image_inter subset_union_left subset_union_right, hinter, image_pair]
  rfl

end RunTemplates

end

end DelaunayChains.LimitFigure
