module

public import DelaunayChains.MaximalChain.RailBalance

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology

variable {n : ℕ} {m z : Fin (n + 1) → ℝ} {h : Fin (n + 2) → ℝ}
  {p q : Fin (n + 2)} {i j : Fin (n + 1)}

def TurnCut (h : Fin (n + 2) → ℝ) (z : Fin (n + 1) → ℝ) (l : Fin (n + 2)) : Prop :=
  l = 0 ∨ l = Fin.last (n + 1) ∨ |Fin.partialSum z l| = h l

structure TurnBlock (h : Fin (n + 2) → ℝ) (z : Fin (n + 1) → ℝ)
    (p q : Fin (n + 2)) : Prop where
  lt : p < q
  left : TurnCut h z p
  right : TurnCut h z q
  interior : ∀ l, p < l → l < q → ¬ TurnCut h z l

def strictBlockDisks (m z : Fin (n + 1) → ℝ) (p q : Fin (n + 2)) : Set (Fin (n + 1)) :=
  {i | i ∈ stripDisks p q ∧ |z i| < m i}

theorem exists_turnBlock (h : Fin (n + 2) → ℝ) (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∃ p q, TurnBlock h z p q ∧ i ∈ stripDisks p q := by
  obtain ⟨p, ⟨hp, hpi⟩, hmax⟩ := Set.exists_max_image
    {l | TurnCut h z l ∧ l ≤ i.castSucc} id (Set.toFinite _) ⟨0, .inl rfl, Fin.zero_le _⟩
  obtain ⟨q, ⟨hq, hiq⟩, hmin⟩ := Set.exists_min_image
    {l | TurnCut h z l ∧ i.succ ≤ l} id (Set.toFinite _)
      ⟨Fin.last _, .inr (.inl rfl), Fin.le_last _⟩
  have hpq := hpi.trans_lt (i.castSucc_lt_succ.trans_le hiq)
  refine ⟨p, q, ⟨hpq, hp, hq, ?_⟩, (mem_stripDisks ..).mpr ⟨hpi, hiq⟩⟩
  intro l hpl hlq hc
  rcases Fin.succ_le_or_le_castSucc l i with hil | hli
  · exact hlq.not_ge (hmin l ⟨hc, hil⟩)
  · exact hpl.not_ge (hmax l ⟨hc, hli⟩)

theorem sum_stripDisks (w : Fin (n + 1) → ℝ) (hpq : p ≤ q) :
    ∑ i ∈ stripDisks p q, w i = Fin.partialSum w q - Fin.partialSum w p := by
  have empty (l : Fin (n + 2)) : stripDisks l l = ∅ := by
    ext i
    simp only [mem_stripDisks, Finset.notMem_empty, iff_false]
    exact fun hi => i.castSucc_lt_succ.not_ge (hi.2.trans hi.1)
  induction q using Fin.induction with
  | zero =>
    obtain rfl := hpq.antisymm (Fin.zero_le _)
    simp [empty]
  | succ j ih =>
    rcases hpq.eq_or_lt with rfl | hj
    · simp [empty]
    have hpj := Fin.le_castSucc_iff.mpr hj
    have ins : stripDisks p j.succ = insert j (stripDisks p j.castSucc) := by
      ext i
      rw [mem_stripDisks, Finset.mem_insert, mem_stripDisks, Fin.succ_le_succ_iff,
        Fin.succ_le_castSucc_iff]
      by_cases he : i = j
      · simp [he, hpj]
      · simp [he, lt_iff_le_and_ne]
    have hout : j ∉ stripDisks p j.castSucc := by simp
    rw [ins, Finset.sum_insert hout, ih hpj, Fin.partialSum_succ]
    abel

theorem partialSum_eq_sum_stripDisks (w : Fin (n + 1) → ℝ) (l : Fin (n + 2)) :
    Fin.partialSum w l = ∑ i ∈ stripDisks 0 l, w i := by
  rw [sum_stripDisks w (Fin.zero_le l), Fin.partialSum_zero, sub_zero]

def pairedTurn (z : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (t : ℝ) (k : Fin (n + 1)) : ℝ :=
  z k + (if k = i then t else 0) - (if k = j then t else 0)

theorem partialSum_pairedTurn (z : Fin (n + 1) → ℝ) (hij : i < j) (t : ℝ) (l : Fin (n + 2)) :
    Fin.partialSum (pairedTurn z i j t) l =
      Fin.partialSum z l + if i.succ ≤ l ∧ l ≤ j.castSucc then t else 0 := by
  simp only [partialSum_eq_sum_stripDisks, pairedTurn, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', mem_stripDisks, Fin.zero_le, true_and]
  rcases Fin.succ_le_or_le_castSucc l j with hj | hj
  · simp [(Fin.strictMono_succ hij).le.trans hj, hj, (j.castSucc_lt_succ.trans_le hj).not_ge]
  · simp [hj, (hj.trans_lt j.castSucc_lt_succ).not_ge]

private theorem eventually_abs_add_le {x a : ℝ} (hx : |x| < a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |x + t| ≤ a := by
  have ht : Tendsto (fun t => |x + t|) (𝓝 (0 : ℝ)) (𝓝 |x|) := by
    simpa only [Pi.add_apply, add_zero] using (continuous_const.add continuous_id' :
      Continuous (fun t : ℝ => x + t)).abs.tendsto 0
  exact (ht.eventually_lt_const hx).mono fun _ h => h.le

theorem TurnBlock.eventually_pairedTurn_mem (B : TurnBlock h z p q)
    (hz : z ∈ turnPolytope m h) (hij : i < j)
    (hi : i ∈ strictBlockDisks m z p q) (hj : j ∈ strictBlockDisks m z p q) :
    ∀ᶠ t in 𝓝 0, pairedTurn z i j t ∈ turnPolytope m h := by
  simp only [turnPolytope, Set.mem_ofPred_eq, eventually_and, eventually_all]
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hki : k = i
    · subst k
      simpa [pairedTurn, hij.ne] using eventually_abs_add_le hi.2
    by_cases hkj : k = j
    · subst k
      have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      simpa [pairedTurn, hij.ne', sub_eq_add_neg] using ht.eventually (eventually_abs_add_le hj.2)
    exact .of_forall fun t => by simp [pairedTurn, hki, hkj, hz.1 k]
  · simp only [partialSum_pairedTurn z hij]
    by_cases ha : i.succ ≤ k.castSucc.succ ∧ k.castSucc.succ ≤ j.castSucc
    · have hpi := ((mem_stripDisks ..).mp hi.1).1
      have hjq := ((mem_stripDisks ..).mp hj.1).2
      have hc := B.interior k.castSucc.succ (hpi.trans_lt (i.castSucc_lt_succ.trans_le ha.1))
        (ha.2.trans_lt (j.castSucc_lt_succ.trans_le hjq))
      simp only [ite_eq_left ha]
      exact eventually_abs_add_le ((hz.2.1 k).lt_of_ne fun he => hc (.inr (.inr he)))
    · exact .of_forall fun _ => by rw [ite_eq_right ha, add_zero]; exact hz.2.1 k
  · exact .of_forall fun t => by
      rw [partialSum_pairedTurn z hij, ite_eq_right (fun h => j.castSucc_lt_last.not_ge h.2),
        add_zero, hz.2.2]

end DelaunayChains.MaximalChain
