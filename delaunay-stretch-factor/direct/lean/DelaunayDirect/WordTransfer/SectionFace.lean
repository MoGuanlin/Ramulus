import DelaunayDirect.WordTransfer.SectionOrder
import DelaunayDirect.WordTransfer.VertexIncidence

namespace DelaunayDirect.WordTransfer.QueryFrame

open DirectModel Real

noncomputable section

structure LiftedIncidence (F : QueryFrame) (T : Triangle) (A B : Pt)
    (fA fB : ℝ) (p : PhysState) : Prop where
  upper : A ∈ T.vertices
  lower : B ∈ T.vertices
  physical : p.IsPhysical
  height : p.h = F.Y T.circumdisk.center / T.circumdisk.radius
  weight_mul_e : T.circumdisk.radius * p.e = (fA - fB) / 2
  upper_position : F.CirclePosition T A (p.φ + p.t)
  lower_position : F.CirclePosition T B (p.φ - p.t)
  upper_range : p.φ + p.t ∈ Set.Icc (F.sectionAngle T) (2 * π - F.sectionAngle T)
  lower_range : p.φ - p.t ∈ Set.Icc (-(F.sectionAngle T)) (F.sectionAngle T)

variable {F : QueryFrame} {T : Triangle} {s s' : F.CrossedSide} {P Q D : Pt}
  {A B A' B' : Pt} {fA fB fA' fB' : ℝ} {p q : PhysState}

theorem CrossedSide.Incident.lifted (h : s.Incident T) (hf : |fA - fB| ≤ dist s.A s.B) :
    F.LiftedIncidence T s.A s.B fA fB (s.state T fA fB) :=
  ⟨h.upper, h.lower, .inr (.inr (h.state_isInterior hf)), rfl, s.weight_mul_e T fA fB,
    h.upper_position, h.lower_position, Set.Ioo_subset_Icc_self h.lift_ranges.1,
    Set.Ioo_subset_Icc_self h.lift_ranges.2⟩

theorem entry_lifts (θ : ℝ) :
    (entryAt θ).φ + (entryAt θ).t = 2 * π - θ ∧ (entryAt θ).φ - (entryAt θ).t = -θ := by
  simp only [entryAt]
  constructor <;> ring

theorem exit_lifts (θ : ℝ) :
    (exitAt θ).φ + (exitAt θ).t = θ ∧ (exitAt θ).φ - (exitAt θ).t = θ := by
  simp [exitAt]

namespace InOpenChord

variable (h : F.InOpenChord T P)

include h

theorem lifted_entry (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X D < F.X P) (fD : ℝ) :
    F.LiftedIncidence T D D fD fD (entryAt (F.sectionAngle T)) := by
  obtain ⟨hu, hb⟩ := entry_lifts (F.sectionAngle T)
  obtain ⟨hu', hb'⟩ := h.entry_positions hd hy hx
  refine ⟨hd, hd, .inl h.entry.1, h.entry.2, by simp [entryAt], ?_, ?_, ?_, ?_⟩
  · rwa [hu]
  · rwa [hb]
  · rw [hu]
    exact ⟨by linarith only [h.angle_mem.2], le_rfl⟩
  · rw [hb]
    exact ⟨le_rfl, neg_le_self h.angle_mem.1.le⟩

theorem lifted_exit (hd : D ∈ T.vertices) (hy : F.Y D = 0) (hx : F.X P < F.X D) (fD : ℝ) :
    F.LiftedIncidence T D D fD fD (exitAt (F.sectionAngle T)) := by
  obtain ⟨hu, hb⟩ := exit_lifts (F.sectionAngle T)
  have he := h.exit_position hd hy hx
  refine ⟨hd, hd, .inr (.inl h.exit.1), h.exit.2, by simp [exitAt], ?_, ?_, ?_, ?_⟩
  · rwa [hu]
  · rwa [hb]
  · rw [hu]
    exact ⟨le_rfl, by linarith only [h.angle_mem.2]⟩
  · rw [hb]
    exact ⟨neg_le_self h.angle_mem.1.le, le_rfl⟩

end InOpenChord

structure LiftOrder (p q : PhysState) : Prop where
  upper : q.φ + q.t ≤ p.φ + p.t
  lower : p.φ - p.t ≤ q.φ - q.t

theorem CrossedSide.Incident.lift_order_of_section (h : s.Incident T) (h' : s'.Incident T)
    (hp : Wbtw ℝ s.A P s.B) (hq : Wbtw ℝ s'.A Q s'.B)
    (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) (fA fB fA' fB' : ℝ) :
    LiftOrder (s.state T fA fB) (s'.state T fA' fB') := by
  rcases h.lift_change_of_section h' hp hq hy hx with ⟨_, hu, hb⟩ | ⟨_, hb, hu⟩
  · exact ⟨hu.le, hb.1.le⟩
  · exact ⟨hu.2.le, hb.ge⟩

theorem LiftedIncidence.order_from_entry (h : F.LiftedIncidence T A B fA fB p) :
    LiftOrder (entryAt (F.sectionAngle T)) p :=
  ⟨h.upper_range.2.trans_eq (entry_lifts _).1.symm, (entry_lifts _).2.trans_le h.lower_range.1⟩

theorem LiftedIncidence.order_to_exit (h : F.LiftedIncidence T A B fA fB p) :
    LiftOrder p (exitAt (F.sectionAngle T)) :=
  ⟨(exit_lifts _).1.trans_le h.upper_range.1, h.lower_range.2.trans_eq (exit_lifts _).2.symm⟩

def rPlus (p q : PhysState) : ℝ := (p.φ + p.t - (q.φ + q.t)) / 2

def rMinus (p q : PhysState) : ℝ := (q.φ - q.t - (p.φ - p.t)) / 2

theorem lift_changes (p q : PhysState) :
    p.t - q.t = rPlus p q + rMinus p q ∧ q.φ - p.φ = rMinus p q - rPlus p q := by
  unfold rPlus rMinus
  constructor <;> ring

theorem LiftOrder.nonneg (ho : LiftOrder p q) : 0 ≤ rPlus p q ∧ 0 ≤ rMinus p q :=
  ⟨div_nonneg (sub_nonneg.mpr ho.upper) zero_le_two,
    div_nonneg (sub_nonneg.mpr ho.lower) zero_le_two⟩

theorem LiftedIncidence.change_bounds (hp : F.LiftedIncidence T A B fA fB p)
    (hq : F.LiftedIncidence T A' B' fA' fB' q) (ho : LiftOrder p q) :
    rPlus p q ∈ Set.Icc 0 π ∧ rMinus p q ∈ Set.Icc 0 π := by
  refine ⟨⟨ho.nonneg.1, ?_⟩, ho.nonneg.2, ?_⟩
  · unfold rPlus
    have h₀ : 0 ≤ F.sectionAngle T := arccos_nonneg _
    linarith only [hp.upper_range.2, hq.upper_range.1, h₀]
  · unfold rMinus
    have hπ : F.sectionAngle T ≤ π := arccos_le_pi _
    linarith only [hp.lower_range.1, hq.lower_range.2, hπ]

theorem CrossedSide.Incident.entry_changes_pos (h : s.Incident T) (fA fB : ℝ) :
    0 < rPlus (entryAt (F.sectionAngle T)) (s.state T fA fB) ∧
    0 < rMinus (entryAt (F.sectionAngle T)) (s.state T fA fB) := by
  rw [rPlus, rMinus, (entry_lifts _).1, (entry_lifts _).2]
  exact ⟨half_pos (sub_pos.mpr h.lift_ranges.1.2), half_pos (sub_pos.mpr h.lift_ranges.2.1)⟩

theorem LiftOrder.guard (ho : LiftOrder p q) : |q.φ - p.φ| ≤ p.t - q.t := by
  rw [(lift_changes p q).1, (lift_changes p q).2, abs_le]
  constructor <;> linarith only [ho.nonneg.1, ho.nonneg.2]

theorem LiftedIncidence.isFaceStep (hp : F.LiftedIncidence T A B fA fB p)
    (hq : F.LiftedIncidence T A' B' fA' fB' q) (ho : LiftOrder p q) : IsFaceStep p q :=
  ⟨hp.physical, hq.physical, hp.height.trans hq.height.symm, ho.guard⟩

end

end DelaunayDirect.WordTransfer.QueryFrame
