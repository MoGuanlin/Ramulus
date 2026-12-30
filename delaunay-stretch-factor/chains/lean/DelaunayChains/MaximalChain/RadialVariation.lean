module

public import DelaunayChains.MaximalChain.AdjacentWedges
public import DelaunayChains.MaximalChain.VariationContacts

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineSubspace Filter Topology Ladder Side

theorem radialPoint_mem_line (a b : Pt) (t : ℝ) :
    radialPoint a b t ∈ line[ℝ, a, b] := by
  rw [radialPoint, add_comm, NormedSpace.normalize, smul_smul]
  exact smul_vsub_vadd_mem_affineSpan_pair _ a b

theorem axisContact_eq_of_mem_line {a b p : Pt} (h : y b < y a)
    (hp : p ∈ line[ℝ, a, b]) (hy : y p = 0) : axisContact a b = p := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [axisContact, ← (lineMap_axis_iff h r).mp hy]

namespace AdjacentWedges

variable {n : ℕ} {C : DiskChain (n + 2)} {j : Fin n} (h : AdjacentWedges C j)

def radialVariation (t : ℝ) : VariationData (n + 2) where
  disk := Function.update
    (Function.update C.disk j.castSucc.succ.castSucc (h.leftTriple.disk t))
    j.castSucc.succ.succ (h.rightTriple.disk t)
  pos := Function.update C.pos (.gate j.castSucc.succ lower) (radialPoint (A C j) (B C j) t)

section Data

variable (t : ℝ)

theorem left_disk :
    (h.radialVariation t).disk j.castSucc.succ.castSucc = h.leftTriple.disk t := by
  simp only [radialVariation, Function.update_of_ne j.castSucc.succ.castSucc_lt_succ.ne,
    Function.update_self]

theorem right_disk :
    (h.radialVariation t).disk j.castSucc.succ.succ = h.rightTriple.disk t :=
  Function.update_self _ _ _

theorem disk_eq {i : Fin (n + 3)} (hl : i ≠ j.castSucc.succ.castSucc)
    (hr : i ≠ j.castSucc.succ.succ) : (h.radialVariation t).disk i = C.disk i := by
  simp only [radialVariation, Function.update_of_ne hr, Function.update_of_ne hl]

theorem moving_lower :
    (h.radialVariation t).pos (.gate j.castSucc.succ lower) = radialPoint (A C j) (B C j) t :=
  Function.update_self _ _ _

theorem pos_eq {z : Tag (n + 2)} (hz : z ≠ .gate j.castSucc.succ lower) :
    (h.radialVariation t).pos z = C.pos z :=
  Function.update_of_ne hz _ _

theorem gate_eq {k : Fin (n + 2)} (hk : k ≠ j.castSucc.succ) (s : Side) :
    (h.radialVariation t).pos (.gate k s) = C.pos (.gate k s) :=
  h.pos_eq t fun e => hk (Tag.gate.inj e).1

theorem gate_upper (k : Fin (n + 2)) :
    (h.radialVariation t).pos (.gate k upper) = C.pos (.gate k upper) :=
  h.pos_eq t (by simp)

end Data

theorem tendstoVariation :
    TendstoVariation h.radialVariation (𝓝 ‖B C j - A C j‖) C where
  disk i := by
    by_cases hl : i = j.castSucc.succ.castSucc
    · simp only [hl, h.left_disk]
      exact h.leftTriple.tendstoDisk
    by_cases hr : i = j.castSucc.succ.succ
    · simp only [hr, h.right_disk]
      exact h.rightTriple.tendstoDisk
    simp only [h.disk_eq _ hl hr]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  pos z := by
    by_cases hz : z = .gate j.castSucc.succ lower
    · simp only [hz, h.moving_lower]
      exact tendsto_radialPoint (A C j) (B C j)
    simp only [h.pos_eq _ hz]
    exact tendsto_const_nhds

theorem eventually_incident :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖, (h.radialVariation t).Incident := by
  filter_upwards [h.eventually_redrawn] with t ht
  obtain ⟨-, -, hl, hr⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [h.disk_eq t (Fin.succ_pos j.castSucc.castSucc).ne (Fin.succ_pos j.castSucc.succ).ne]
    exact C.source_on
  · rw [h.disk_eq t (Fin.castSucc_lt_last j.castSucc.succ).ne'
      (Fin.castSucc_lt_last j.succ.succ).ne']
    exact C.sink_on
  intro k s
  by_cases hk : k = j.castSucc.succ
  · subst k
    rw [h.left_disk, h.right_disk]
    cases s
    · rw [h.gate_upper]
      exact ⟨hl.tip_on, hr.tip_on⟩
    · rw [h.moving_lower]
      exact ⟨hl.moving_on, hr.moving_on⟩
  rw [h.gate_eq t hk]
  constructor
  · by_cases he : k.castSucc = j.castSucc.succ.succ
    · rw [he, h.right_disk, show k = j.succ.succ from Fin.strictMono_castSucc.injective he]
      cases s
      · rw [h.right_tip]
        exact hr.tip_on
      · exact hr.fixed_on
    rw [h.disk_eq t (Fin.strictMono_castSucc.injective.ne hk) he]
    exact (C.gate_on k s).1
  · by_cases he : k.succ = j.castSucc.succ.castSucc
    · rw [he, h.left_disk, show k = j.castSucc.castSucc from Fin.strictMono_succ.injective he]
      cases s
      · rw [h.left_tip]
        exact hl.tip_on
      · exact hl.fixed_on
    rw [h.disk_eq t he (Fin.strictMono_succ.injective.ne hk)]
    exact (C.gate_on k s).2

theorem eventually_contacts :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖, (h.radialVariation t).HasOrderedContacts :=
  h.tendstoVariation.eventually_hasOrderedContacts h.eventually_incident
    (.of_forall fun _ => ⟨C.source_axis, C.sink_axis⟩)

variable {t : ℝ} (hc : (h.radialVariation t).HasOrderedContacts)
include hc

theorem gate_line (k : Fin (n + 2)) :
    line[ℝ, (h.radialVariation t).pos (.gate k upper), (h.radialVariation t).pos (.gate k lower)] =
      line[ℝ, C.pos (.gate k upper), C.pos (.gate k lower)] := by
  by_cases hk : k = j.castSucc.succ
  · subst k
    have hn := (hc.isChord _ j.castSucc.succ (.inl rfl)).ne
    rw [h.gate_upper, h.moving_lower] at hn ⊢
    exact affineSpan_pair_eq_of_right_mem_of_ne (radialPoint_mem_line _ _ _) hn.symm
  rw [h.gate_eq t hk, h.gate_eq t hk]

theorem contact_eq : (h.radialVariation t).contact = C.contact := by
  funext l
  cases l using Fin.cases with
  | zero => rw [C.start]; rfl
  | succ l =>
    cases l using Fin.lastCases with
    | last => rw [Fin.succ_last, VariationData.finish, C.finish]; rfl
    | cast k =>
      rw [← axisContact_eq_contact C k]
      symm
      apply axisContact_eq_of_mem_line ((C.straddle k).2.trans (C.straddle k).1) _ (hc.axis _)
      rw [← h.gate_line hc k, VariationData.contact_gate]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end AdjacentWedges
end DelaunayChains.MaximalChain
