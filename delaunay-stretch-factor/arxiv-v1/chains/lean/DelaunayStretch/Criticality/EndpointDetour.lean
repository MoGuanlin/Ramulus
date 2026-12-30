module

public import DelaunayStretch.Criticality.RadiusLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Set
open scoped Topology

theorem dist_axis_eq_abs_sub (a b : ℝ) :
    dist (!₂[a, 0] : Pt) !₂[b, 0] = |a - b| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq_coordinates, sq_abs]
  change (a - b) ^ 2 + ((0 : ℝ) - 0) ^ 2 = _
  ring

namespace DiskChain

def endpointDetour (a b : ℝ) (p : Pt) : ℝ :=
  1 + (dist !₂[a, 0] p + dist p !₂[b, 0] - dist (!₂[a, 0] : Pt) !₂[b, 0])

theorem endpointDetour_on_axis {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    endpointDetour a b !₂[t, 0] = 1 + (|a - t| + |t - b| - (b - a)) := by
  rw [endpointDetour, dist_axis_eq_abs_sub, dist_axis_eq_abs_sub, dist_axis_eq_abs_sub,
    abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]

theorem endpointDetour_eq_one_iff {a b t : ℝ} (hab : a ≤ b) :
    endpointDetour a b !₂[t, 0] = 1 ↔ t ∈ Icc a b := by
  rw [endpointDetour_on_axis hab]
  constructor
  · intro he
    constructor
    · linarith only [he, le_abs_self (a - t), neg_le_abs (t - b)]
    · linarith only [he, neg_le_abs (a - t), le_abs_self (t - b)]
  · intro ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring

variable {n : ℕ} {C : ℕ → DiskChain n} {A : AxialData n} {j : Fin n} {s : Side}
  {p : Pt} {t : ℝ}

namespace HasAxialLimit

variable (hA : HasAxialLimit C A)
include hA

theorem contact_neighbors (j : Fin n) :
    A.contact j.castSucc.succ ∈ Icc (A.contact j.castSucc.castSucc) (A.contact j.succ.succ) :=
  ⟨hA.monotone_contact j.castSucc.castSucc_lt_succ.le,
    hA.monotone_contact (Fin.succ_le_succ_iff.mpr j.castSucc_lt_succ.le)⟩

theorem tendsto_brokenLength_update_contact (j : Fin n) {z : ℕ → Pt}
    (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun k => brokenLength (Function.update (C k).contact j.castSucc.succ (z k)))
      atTop (𝓝 (endpointDetour (A.contact j.castSucc.castSucc) (A.contact j.succ.succ) p)) := by
  have hl := hA.tendsto_contact j.castSucc.castSucc
  have hr := hA.tendsto_contact j.succ.succ
  refine ((((hl.dist hz).add (hz.dist hr)).sub (hl.dist hr)).const_add 1).congr fun k => ?_
  rw [(C k).brokenLength_update_contact, (hA.normalized k).L_eq_one]
  rfl

end HasAxialLimit

end DiskChain
end DelaunayStretch
