import DelaunayChains.LabelExtension.IncomingFrame
import DelaunayChains.LabelExtension.PieceJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open Set Switch

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ d z w : Pt} {κ : ℝ} {l m : ℕ}

theorem periodMap_injective (hk : 0 < κ) (τ : Pt) (l : ℕ) :
    Function.Injective (periodMap τ κ l) := by
  intro z w he
  rwa [← dist_eq_zero, dist_periodMap hk.le, mul_eq_zero_iff_left (pow_pos hk l).ne',
    dist_eq_zero] at he

namespace UnitPeriod

theorem Joins.periodMap_one_entry (hj : P.Joins τ d κ) (i : RunSite) :
    periodMap τ κ 1 (entry N i) = conjPt (P.U.site i P.U.g) := by
  rw [periodMap_one_of_fixed hj.fixed]
  cases i
  · exact hj.short_end.symm
  · exact hj.long_end.symm

namespace Tests

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ)
include h hk

theorem tip_notMem_level (l : ℕ) : τ ∉ periodMap τ κ l '' P.sites := by
  intro ht
  apply h.tip_notMem
  rw [← (periodMap_injective hk.pos τ l).mem_set_image, periodMap_tip]
  exact ht

theorem periodMap_eq_entry_iff (i : RunSite) (hz : z ∈ P.sites) :
    periodMap τ κ l z = entry N i ↔ l = 0 ∧ z = entry N i := by
  cases l with
  | zero => simp
  | succ l =>
    have hn := Set.disjoint_left.mp (h.fan_disjoint_laterSites hk) (entry_mem_fan N i)
    exact iff_of_false (fun he => hn (he ▸ periodMap_mem_laterSites (Nat.succ_pos l) hz))
      (fun he => Nat.succ_ne_zero l he.1)

variable (hj : P.Joins τ d κ)
include hj

theorem sites_inter_laterSites :
    P.sites ∩ P.laterSites τ κ = periodMap τ κ 1 '' {apex N, normal (startAngle N)} := by
  have hr := P.next_incoming hk.pos hj.short_end hj.long_end
  rw [sites, ← insert_union, union_inter_distrib_right, (h.fan_disjoint_laterSites hk).inter_eq,
    empty_union, ← P.periodMap_next_sites hk.pos hj.fixed, ← P.periodMap_forwardSites,
    ← image_inter (periodMap_injective hk.pos τ 1), h.incoming_inter_forwardSites hk hr]

theorem level_eq_iff_of_lt (hlm : l < m) (hz : z ∈ P.sites) (hw : w ∈ P.sites) :
    periodMap τ κ l z = periodMap τ κ m w ↔
      m = l + 1 ∧ ∃ i, z = conjPt (P.U.site i P.U.g) ∧ w = entry N i := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlm
    rw [Nat.add_assoc, periodMap_add, (periodMap_injective hk.pos τ l).eq_iff]
    intro he
    have hi : z ∈ P.sites ∩ P.laterSites τ κ :=
      ⟨hz, he.symm ▸ periodMap_mem_laterSites (Nat.succ_pos k) hw⟩
    rw [h.sites_inter_laterSites hk hj, ← range_entry] at hi
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hi
    rw [Nat.add_comm k 1, periodMap_add] at he
    have he' := periodMap_injective hk.pos τ 1 (he.symm.trans hi.symm)
    obtain ⟨rfl, hw'⟩ := (h.periodMap_eq_entry_iff hk i hw).mp he'
    exact ⟨rfl, i, hi.symm.trans (hj.periodMap_one_entry i), hw'⟩
  · rintro ⟨rfl, i, rfl, rfl⟩
    rw [periodMap_add, hj.periodMap_one_entry]

theorem outgoing_eq_later_level_iff (hlm : l < m) (i : RunSite) {s : ℝ}
    (hs : s ∈ Icc P.U.a P.U.g) (hw : w ∈ P.sites) :
    periodMap τ κ l (conjPt (P.U.site i s)) = periodMap τ κ m w ↔
      s = P.U.g ∧ m = l + 1 ∧ w = entry N i := by
  rw [h.level_eq_iff_of_lt hk hj hlm (P.outgoing_mem_sites i hs) hw]
  constructor
  · rintro ⟨rfl, j, he, rfl⟩
    obtain ⟨rfl, rfl⟩ := (P.U.site_eq_site_iff hs (right_mem_Icc.mpr P.U.ordered.le)).mp
      (conjPt.injective he)
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, i, rfl, rfl⟩

theorem adjacent_inter (l : ℕ) :
    periodMap τ κ l '' P.sites ∩ periodMap τ κ (l + 1) '' P.sites =
      periodMap τ κ (l + 1) '' {apex N, normal (startAngle N)} := by
  rw [← range_entry]
  apply Subset.antisymm
  · rintro _ ⟨⟨z, hz, he⟩, w, hw, rfl⟩
    obtain ⟨_, i, _, rfl⟩ := (h.level_eq_iff_of_lt hk hj (Nat.lt_succ_self l) hz hw).mp he
    exact mem_image_of_mem _ (mem_range_self i)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hg := right_mem_Icc.mpr P.U.ordered.le
    exact ⟨⟨_, P.outgoing_mem_sites i hg, (h.outgoing_eq_later_level_iff hk hj
      (Nat.lt_succ_self l) i hg (P.entry_mem_sites i)).mpr ⟨rfl, rfl, rfl⟩⟩,
      mem_image_of_mem _ (P.entry_mem_sites i)⟩

theorem nonadjacent_disjoint (hlm : l + 1 < m) :
    Disjoint (periodMap τ κ l '' P.sites) (periodMap τ κ m '' P.sites) :=
  disjoint_image_image fun _ hz _ hw he => hlm.ne'
    ((h.level_eq_iff_of_lt hk hj ((Nat.lt_succ_self l).trans hlm) hz hw).mp he).1

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
