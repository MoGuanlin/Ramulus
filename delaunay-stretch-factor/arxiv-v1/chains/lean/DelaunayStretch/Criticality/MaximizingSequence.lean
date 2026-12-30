module

public import DelaunayStretch.Criticality.Normalization
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Set
open scoped Topology

variable {m n : ℕ}

theorem tendsto_pt_iff {ι : Type*} {l : Filter ι} {p : ι → Pt} {q : Pt} :
    Tendsto p l (𝓝 q) ↔
      Tendsto (fun k => x (p k)) l (𝓝 (x q)) ∧ Tendsto (fun k => y (p k)) l (𝓝 (y q)) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isEmbedding.tendsto_nhds_iff,
    tendsto_pi_nhds, Fin.forall_fin_two]
  rfl

namespace DiskChain

variable {C : ℕ → DiskChain n} {φ : ℕ → ℕ}

structure AxialData (n : ℕ) where
  contact : Fin (n + 2) → ℝ
  left : Fin (n + 1) → ℝ
  right : Fin (n + 1) → ℝ

def AxialData.centerX (A : AxialData n) (i : Fin (n + 1)) : ℝ :=
  (A.left i + A.right i) / 2

structure HasAxialLimit (C : ℕ → DiskChain n) (A : AxialData n) : Prop where
  normalized : ∀ k, (C k).IsNormalized
  tendsto_x_contact : ∀ j, Tendsto (fun k => x ((C k).contact j)) atTop (𝓝 (A.contact j))
  tendsto_left : ∀ i, Tendsto (fun k => ((C k).disk i).axialLeft) atTop (𝓝 (A.left i))
  tendsto_right : ∀ i, Tendsto (fun k => ((C k).disk i).axialRight) atTop (𝓝 (A.right i))

theorem exists_axialLimit_subseq (hC : ∀ k, (C k).IsNormalized) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : AxialData n, HasAxialLimit (C ∘ φ) A := by
  have box (m : ℕ) : IsCompact {v : Fin m → ℝ | ∀ i, v i ∈ Icc 0 1} :=
    isCompact_pi_infinite (s := fun _ : Fin m => Icc (0 : ℝ) 1) fun _ => isCompact_Icc
  let coords (k : ℕ) := (fun j => x ((C k).contact j), fun i => ((C k).disk i).axialLeft,
    fun i => ((C k).disk i).axialRight)
  have hc := (box (n + 2)).prod ((box (n + 1)).prod (box (n + 1)))
  obtain ⟨⟨c, l, r⟩, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := coords) fun k =>
    ⟨(hC k).x_contact_mem, fun i => ((hC k).axial_mem i).1, fun i => ((hC k).axial_mem i).2⟩
  exact ⟨φ, hφ, ⟨c, l, r⟩, fun k => hC (φ k), tendsto_pi_nhds.mp ht.fst_nhds,
    tendsto_pi_nhds.mp ht.snd_nhds.fst_nhds, tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds⟩

namespace HasAxialLimit

variable {A : AxialData n} (h : HasAxialLimit C A)
include h

theorem subseq (hφ : StrictMono φ) : HasAxialLimit (C ∘ φ) A :=
  ⟨fun k => h.normalized (φ k), fun j => (h.tendsto_x_contact j).comp hφ.tendsto_atTop,
    fun i => (h.tendsto_left i).comp hφ.tendsto_atTop,
    fun i => (h.tendsto_right i).comp hφ.tendsto_atTop⟩

theorem tendsto_contact (j : Fin (n + 2)) :
    Tendsto (fun k => (C k).contact j) atTop (𝓝 !₂[A.contact j, 0]) := by
  refine tendsto_pt_iff.mpr ⟨h.tendsto_x_contact j, ?_⟩
  exact tendsto_const_nhds.congr fun k => ((C k).axis j).symm

theorem contact_zero : A.contact 0 = 0 := by
  refine tendsto_nhds_unique_of_forall (h.tendsto_x_contact 0) tendsto_const_nhds fun k => ?_
  rw [(C k).start, (h.normalized k).source]
  rfl

theorem contact_last : A.contact (Fin.last (n + 1)) = 1 := by
  refine tendsto_nhds_unique_of_forall (h.tendsto_x_contact _) tendsto_const_nhds fun k => ?_
  rw [(C k).finish, (h.normalized k).sink]
  rfl

theorem monotone_contact : Monotone A.contact :=
  fun _ _ hij => le_of_tendsto_of_tendsto' (h.tendsto_x_contact _) (h.tendsto_x_contact _)
    fun k => (C k).contacts.monotone hij

theorem axial_mem (i : Fin (n + 1)) :
    A.left i ∈ Icc (0 : ℝ) 1 ∧ A.right i ∈ Icc (0 : ℝ) 1 :=
  ⟨isClosed_Icc.mem_of_tendsto (h.tendsto_left i)
      (Eventually.of_forall fun k => ((h.normalized k).axial_mem i).1),
    isClosed_Icc.mem_of_tendsto (h.tendsto_right i)
      (Eventually.of_forall fun k => ((h.normalized k).axial_mem i).2)⟩

theorem contact_bounds (i : Fin (n + 1)) :
    A.left i ≤ A.contact i.castSucc ∧ A.contact i.castSucc ≤ A.contact i.succ ∧
    A.contact i.succ ≤ A.right i :=
  ⟨le_of_tendsto_of_tendsto' (h.tendsto_left i) (h.tendsto_x_contact _)
      fun k => ((C k).contact_bounds i).1,
    h.monotone_contact i.castSucc_lt_succ.le,
    le_of_tendsto_of_tendsto' (h.tendsto_x_contact _) (h.tendsto_right i)
      fun k => ((C k).contact_bounds i).2.2⟩

theorem tendsto_centerX (i : Fin (n + 1)) :
    Tendsto (fun k => x ((C k).disk i).center) atTop (𝓝 (A.centerX i)) :=
  (((h.tendsto_left i).add (h.tendsto_right i)).div_const 2).congr fun k =>
    (((C k).disk i).center_coordinates ((C k).abs_y_center_lt_radius i).le).1.symm

theorem monotone_centerX : Monotone A.centerX :=
  fun _ _ hij => le_of_tendsto_of_tendsto' (h.tendsto_centerX _) (h.tendsto_centerX _)
    fun k => (C k).centers.monotone hij

theorem tendsto_y_center_sq (i : Fin (n + 1)) {r : ℝ}
    (hr : Tendsto (fun k => ((C k).disk i).radius) atTop (𝓝 r)) :
    Tendsto (fun k => y ((C k).disk i).center ^ 2) atTop
      (𝓝 (r ^ 2 - (A.right i - A.left i) ^ 2 / 4)) :=
  ((hr.pow 2).sub ((((h.tendsto_right i).sub (h.tendsto_left i)).pow 2).div_const 4)).congr
    fun k => (((C k).disk i).center_coordinates ((C k).abs_y_center_lt_radius i).le).2.symm

end HasAxialLimit
end DiskChain
end DelaunayStretch
