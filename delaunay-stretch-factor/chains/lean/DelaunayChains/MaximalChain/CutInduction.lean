module

public import DelaunayChains.MaximalChain.AlignedWalk

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ} {p j q : Fin (n + 2)} {C : DiskChain n} {s t a : Side}
  {v : Fin (n + 2) → Pt}

theorem P_le_R_mul_L_of_bddAbove (C : DiskChain n) (hk : n + 1 ≤ k)
    (hb : BddAbove (chainRatios k)) : C.P ≤ R_n k * C.L :=
  (div_le_iff₀ C.L_pos).mp (le_csSup hb ⟨n, C, hk, rfl⟩)

theorem StripEstimate.of_interior (h : InteriorStripMin p q C s t v)
    (hk : 2 ≤ q.val - p.val) (hb : BddAbove (chainRatios (q.val - p.val))) :
    StripEstimate p q C s t := by
  have r := StripSize.of_lt (p := p) (q := q) (by omega)
  refine (h.stripDist_le_aligned_P hk r).trans ?_
  rw [← h.alignedChain_L hk r (h.aligned_ordered hk r)]
  exact P_le_R_mul_L_of_bddAbove _ (by omega) hb

theorem stripEstimate_of_bddAbove (C : DiskChain n) (s t : Side)
    (hb : BddAbove (chainRatios k)) (hpq : p < q) (hk : q.val - p.val ≤ k) :
    StripEstimate p q C s t := by
  induction k generalizing p q s t with
  | zero => omega
  | succ k ih =>
    by_cases htwo : 2 ≤ q.val - p.val
    · have hcap := hb.mono (chainRatios_mono hk)
      by_cases he : HasEndpointMin p q C s t
      · obtain ⟨v, hv, hmin, j, ⟨hpj, hjq⟩, a, hcut⟩ := he
        have hprev := hb.mono (chainRatios_mono (Nat.le_succ k))
        exact StripEstimate.of_endpoint hpj hjq hv hmin hcut
          (ih s a hprev hpj (by omega)) (ih a t hprev hjq (by omega)) hcap
      · obtain ⟨v, h⟩ := exists_interiorStripMin hpq he
        exact StripEstimate.of_interior h htwo hcap
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le p).trans_lt hpq).ne'
      have hp : p = i.castSucc := by
        simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hpq htwo ⊢
        omega
      rw [hp]
      exact stripEstimate_one C s t i

theorem stripDist_le_endpoint_of_bddAbove (hpj : p < j) (hjq : j < q)
    (hv : v ∈ stripVisits p q C s t) (hcut : v j = C.pos (tag j a))
    (hb : BddAbove (chainRatios (q.val - p.val - 1))) :
    stripDist p q C s t ≤ R_n (q.val - p.val - 1) * stripLength p q v :=
  stripDist_le_endpoint hpj hjq hv hcut
    (stripEstimate_of_bddAbove C s a hb hpj (by omega))
    (stripEstimate_of_bddAbove C a t hb hjq (by omega)) hb

theorem full_stripVisits (s t : Side) (hv : ∀ i, v i ∈ C.G i) :
    v ∈ stripVisits 0 (Fin.last (n + 1)) C s t := by
  refine ⟨hv, ?_, ?_⟩
  · simpa [DiskChain.G] using hv 0
  · simpa [DiskChain.G] using hv (Fin.last (n + 1))

theorem P_le_endpoint_of_bddAbove {j : Fin n} (hv : ∀ i, v i ∈ C.G i)
    (hcut : v j.castSucc.succ = C.pos (.gate j a)) (hb : BddAbove (chainRatios n)) :
    C.P ≤ R_n n * stripLength 0 (Fin.last (n + 1)) v := by
  have hj : j.castSucc.succ < Fin.last (n + 1) := j.succ.castSucc_lt_last
  have he : v j.castSucc.succ = C.pos (tag j.castSucc.succ a) := by rwa [tag_gate]
  have h := stripDist_le_endpoint_of_bddAbove (Fin.succ_pos _) hj
    (full_stripVisits upper upper hv) he (by simpa using hb)
  simpa only [stripDist_full, Fin.val_last, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel] using h

end DelaunayChains.MaximalChain
