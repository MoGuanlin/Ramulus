import DelaunayChains.SaturatedGates.ForwardPath
import DelaunayChains.SaturatedGates.RailSimilarity

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder

variable {n : ℕ} {G : GateData n} {C A : DiskChain n} {f g : Pt → Pt}

structure GateData.TransportsStrip (G : GateData n) (C : DiskChain n) (f : Pt → Pt)
    (l r : ℕ) : Prop where
  pos : ∀ v, l ≤ column v → column v ≤ r → G.pos v = f (C.pos v)
  center : ∀ i : Fin (n + 1), l ≤ i.val → i.val < r →
    (G.disk i).center = f (C.disk i).center

theorem GateData.TransportsStrip.edge {l r : ℕ} (h : G.TransportsStrip C f l r)
    {e : Edge n} (hl : l ≤ column e.left) (hr : column e.right ≤ r) : G.Transports C f e := by
  cases e with
  | rung j => exact ⟨h.pos _ hl hr, h.pos _ hl hr, trivial⟩
  | rail i s =>
    have hi : l ≤ i.val := by simpa only [Edge.left, column_tag, Fin.val_castSucc] using hl
    have hj : i.val + 1 ≤ r := by simpa only [Edge.right, column_tag, Fin.val_succ] using hr
    refine ⟨h.pos _ hl ?_, h.pos _ ?_ hr, h.center i hi hj⟩
    · simpa only [Edge.left, column_tag, Fin.val_castSucc] using Nat.le_of_succ_le hj
    · simpa only [Edge.right, column_tag, Fin.val_succ] using Nat.le_succ_of_le hi

theorem railPair_outer_costs {z w : ℂ} {a : Pt} {j : Fin n} {s : Side}
    (hf : IsDirectSimilarity f z) (hg : IsDirectSimilarity g w)
    (hl : G.TransportsStrip C f 0 j.val) (hr : G.TransportsStrip C g (j.val + 2) (n + 1))
    (hd : A.disk = (G.aligned a).disk) (hp : A.pos = (G.aligned a).pos)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    {q : (graph n).Walk (.inl .source) (.inl (tag j.castSucc.castSucc s))}
    {r : (graph n).Walk (.inl (tag j.succ.succ s)) (.inl .sink)}
    (he : p.val = (q.append (railPair j s)).append r) :
    walkCost (cost A.weight) q = ‖z‖ * walkCost (cost C.weight) q ∧
    walkCost (cost A.weight) r = ‖w‖ * walkCost (cost C.weight) r := by
  obtain ⟨hq, hr'⟩ := railPair_outer_columns p he
  have last (v : Tag n) : column v ≤ n + 1 := by cases v <;> simp [column]
  exact ⟨hf.aligned_walkCost hd hp q fun e h => hl.edge (Nat.zero_le _) (hq e h),
    hg.aligned_walkCost hd hp r fun e h => hr.edge (hr' e h) (last _)⟩

end DelaunayChains.SaturatedGates
