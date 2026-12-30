module

public import DelaunayStretch.Criticality.DeleteRuns

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder

variable {n m k : ℕ}

namespace DiskChain
namespace WeakChain

theorem MergesTo.count_eq_iff_of_deletesTo {W : WeakChain n} {V : WeakChain k}
    {U : WeakChain m} (hm : W.MergesTo V) (hd : StrictMono fun i => x (V.disk i).center)
    (hr : V.DeletesTo U) (hc : StrictMono fun j => x (U.contact j)) :
    m = n ↔ StrictMono (fun i => x (W.disk i).center) ∧ StrictMono (fun j => x (W.contact j)) := by
  cases hm with
  | refl => rw [and_iff_right hd, hr.count_eq_iff hc]
  | @step n k W V j he rest =>
    exact iff_of_false (Nat.lt_succ_of_le (hr.count_le.trans rest.count_le)).ne
      fun hs => W.strictMono_centers_iff.mp hs.1 j he

end WeakChain

end DiskChain

end DelaunayStretch
