import TorusFiveArborPeaksCombined
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

variable {S:Finset ℕ}
def flags (S:Finset ℕ) (d:ℕ):ℕ:=if d∈S then 0 else 1

theorem flag_sum (E:∀j∈S,j≤D):steps (flags S) (D+1)+S.card=D+1:=by
  have K:S⊆range (D+1):=fun j h=>mem_range.mpr (Nat.lt_succ_of_le (E _ h))
  have J:(∑j∈range (D+1),if j∈S then 1 else 0)=S.card:=by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr K]
    simp
  rw [←J,steps,←sum_add_distrib]
  calc
    _ = ∑_j∈range (D+1),1:=by
      apply sum_congr rfl
      intro i _
      unfold flags
      split <;>simp
    _ = _:=by simp

theorem group (odd:2<p) (H:Feasible p (a+1) n z)
    (low:∀j∈S,Weak p a j z) (endpt:D∈S) (le:∀j∈S,j≤D) (counts:k+S.card=D+1)
    (room:k≤a):∃m w,Reduction p a n (D+1) k z m w:=by
  have X:steps (flags S) (D+1)=k:=Nat.add_right_cancel ((flag_sum le).trans counts.symm)
  rw [←X] at room ⊢
  apply combined (.inl odd) H _ _ _ room
  · intro j _;unfold flags;split <;>decide
  · intro j _ V
    apply low
    by_contra v
    simp [flags,v] at V
  simp [flags,endpt]

theorem bound (odd:2<p) (H:Feasible p (a+1) n z)
    (low:∀j∈S,Weak p a j z) (endpt:D∈S) (le:∀j∈S,j≤D) (counts:k+S.card=D+1)
    (room:k≤a):heightIndex p (a-k+1)+(D+1+k)≤n:=by
  obtain ⟨m,w,Y⟩:=group odd H low endpt le counts room
  have E:=(feasible_iff (show 0<a-k+1 by omega)
    (Y.graph.high_odd odd).le).mp ⟨w,Y.graph⟩
  exact (Nat.add_le_add_right E _).trans_eq Y.cost

#print axioms group
#print axioms bound

end Peaks

end Depth

end Torus.Pencil.Arbor
