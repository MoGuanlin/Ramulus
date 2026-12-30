import DelaunayDirect.WordTransfer.SectionCover
import DelaunayDirect.WordTransfer.SectionComparison
import DelaunayDirect.WordTransfer.SharedSide

namespace DelaunayDirect.WordTransfer

open DirectModel

namespace Consecutive

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S}
  {L : Triangle} {a b : ℝ} {C : ℝ} {f : S → ℝ}

private theorem end_vertex (huv : Consecutive u v) (hL : L ∈ D.triangles)
    (hl : huv.frame.RightSection L a b) (hb : b = dist u v) : v.val ∈ L.vertices := by
  apply vertex_of_site_mem_region hL v.property
  rw [← show huv.frame.axis (dist u v) = v.val from huv.frame.axis_dist, ← hb]
  exact hl.right_mem

private theorem chord_of_crossing (huv : Consecutive u v) (hL : L ∈ D.triangles)
    {P : Pt} (hp : P ∈ crossings D u v) (hl : P ∈ L.region) : huv.frame.InOpenChord L P :=
  .of_mem_region (huv.frame.sbtw_iff.mp hp.1).1 hl
    (fun h => huv.notMem hp.1 (D.vertices_subset L hL h))

private def remaining (huv : Consecutive u v) (D : DelaunayTriangulation S) (b : ℝ) : Set Pt :=
  {P ∈ crossings D u v | b ≤ huv.frame.X P}

private theorem remaining_lt (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hp : huv.frame.axis a ∈ crossings D u v) (hab : a < b) :
    (huv.remaining D b).ncard < (huv.remaining D a).ncard := by
  have sub : huv.remaining D b ⊆ huv.remaining D a :=
    fun _ hz => ⟨hz.1, hab.le.trans hz.2⟩
  have fin : (huv.remaining D a).Finite := (huv.finite_crossings hn).subset fun _ hz => hz.1
  apply Set.ncard_lt_ncard _ fin
  exact (Set.ssubset_iff_of_subset sub).mpr ⟨huv.frame.axis a, ⟨hp, (huv.frame.X_axis a).ge⟩,
    fun hz => hab.not_ge (hz.2.trans_eq (huv.frame.X_axis a))⟩

theorem value_le_at_section_end (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hf : EdgeLabels D f) (hpass : ∀ W : PhysWord, W.PassesAt C)
    (hL : L ∈ D.triangles) (hl : huv.frame.RightSection L a b) (hb : b < dist u v) :
    huv.frame.axis b ∈ crossings D u v ∧
      ∃ (s : huv.frame.CrossedSide) (hs : s.Incident L), Sbtw ℝ s.A (huv.frame.axis b) s.B ∧
        f v - C * huv.frame.X v.val ≤ hs.siteValue hL C f := by
  generalize hcount : (huv.remaining D b).ncard = n
  induction n using Nat.strong_induction_on generalizing L a b with
  | ind n ih =>
    subst n
    obtain ⟨R, hR, c, hr, hp, s, hsL, hsR, hs⟩ := huv.next_section hn hL hl hb
    have hy := (huv.frame.Y_axis b).trans (huv.frame.Y_axis c).symm
    have hx : huv.frame.X (huv.frame.axis b) < huv.frame.X (huv.frame.axis c) := by
      rw [huv.frame.X_axis, huv.frame.X_axis]
      exact hr.lt
    have across : hsR.siteValue hR C f ≤ hsL.siteValue hL C f :=
      hsL.value_le_of_section hsR hpass hf hL hR hs.wbtw hr.right_mem hy hx
    refine ⟨hp, s, hsL, hs, le_trans ?_ across⟩
    rcases hr.end_le.lt_or_eq with hc | hc
    · obtain ⟨_, s', hs', hsbtw, hv⟩ := ih _ (huv.remaining_lt hn hp hr.lt) hR hr hc rfl
      exact hv.trans (hsR.value_le_in_triangle hs' hR hf hpass hs.wbtw hsbtw.wbtw hy hx)
    · have hv := huv.end_vertex hR hr hc
      apply hsR.value_le_to_exit hR hf hpass hv huv.frame.Y_v
        (huv.chord_of_crossing hR hp hr.left_mem)
      rw [huv.frame.X_axis, show huv.frame.X v.val = dist u v from huv.frame.X_v]
      exact hb

theorem label_lt_of_nonedge (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hf : EdgeLabels D f) (hpass : ∀ W : PhysWord, W.PassesAt C) :
    f v - f u < C * dist u v := by
  obtain ⟨L, hL, b, hl⟩ := huv.exists_rightSection D le_rfl (dist_pos.mpr huv.ne)
  have hu : u.val ∈ L.vertices := by
    apply vertex_of_site_mem_region hL u.property
    rw [← show huv.frame.axis 0 = u.val from huv.frame.axis_zero]
    exact hl.left_mem
  have hb : b < dist u v := hl.end_le.lt_of_ne fun he =>
    hn ⟨huv.ne, L, hL, hu, huv.end_vertex hL hl he⟩
  obtain ⟨hp, s, hs, _, hv⟩ := huv.value_le_at_section_end hn hf hpass hL hl hb
  have xu : huv.frame.X u.val = 0 := huv.frame.X_u
  have hx : huv.frame.X u.val < huv.frame.X (huv.frame.axis b) := by
    rw [xu, huv.frame.X_axis]
    exact hl.end_pos
  have drop := hv.trans_lt (hs.value_lt_from_entry hL hf hpass (D := u) hu huv.frame.Y_u
    (huv.chord_of_crossing hL hp hl.right_mem) hx)
  rw [xu, mul_zero, sub_zero, show huv.frame.X v.val = dist u v from huv.frame.X_v] at drop
  exact sub_lt_comm.mp drop

end Consecutive

theorem direct_upper_bound {C : ℝ} (hC : 1 < C) (hpass : ∀ W : PhysWord, W.PassesAt C) :
    DelaunayUpperBound C := by
  apply upperBound_of_consecutive_labels hC
  intro S D u v huv hn f hf
  exact (huv.label_lt_of_nonedge hn hf hpass).le

end DelaunayDirect.WordTransfer
