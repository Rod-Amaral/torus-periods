import TorusFiveArborPeaksGroup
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
theorem base (p:ℕ) [Fact p.Prime] (o:2<p) (a:ℕ):
    2*(a+1)≤heightIndex p (a+1):=by
  by_cases e:a=0
  · rw [e,Nat.zero_add,Torus.Chain.onePrice o]
  exact le_trans (by omega) (odd_index (by omega:1<a+1) o)

theorem sizes (odd:2<p) (H:Feasible p (a+1) n z)
    (low:∀j∈S,Weak p a j z) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n):
    2*(a+1)+S.card≤n ∧ (D+(a+1)+2<n → 2*(a+1)+S.card<n):=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le' (show S.card≤D+1 by
    have V:=flag_sum le;omega)
  by_cases K:k≤a
  · have Z:=bound odd H low endpt le E.symm K
    have Y:=base p odd (a-k)
    refine ⟨by omega,?_⟩
    intro W
    by_cases J:k=a
    · omega
    have:=odd_index (by omega:1<a-k+1) odd
    omega
  omega

theorem limit (odd:2<p) (H:Feasible p (a+1) n z)
    (low:∀j∈S,Weak p a j z) (room:∀j∈S,j+(a+1)<n):
    2*(a+1)+S.card≤n:=by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.add_zero]
    exact (base p odd a).trans ((feasible_iff (by omega:0<a+1)
      (H.high_odd odd).le).mp ⟨z,H⟩)
  have J:=S.max'_mem h
  exact (sizes odd H low J (fun j hj=>S.le_max' j hj) (room _ J)).1

theorem inner_limit (odd:2<p) (ha:0<a) (H:Feasible p (a+1) n z)
    (low:∀j∈S,Weak p a j z) (room:∀j∈S,j+(a+1)+2<n):
    2*(a+1)+S.card<n:=by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.add_zero]
    exact (odd_index (by omega:1<a+1) odd).trans ((feasible_iff (by omega:0<a+1)
      (H.high_odd odd).le).mp ⟨z,H⟩)
  have J:=S.max'_mem h
  have:=room _ J
  exact (sizes odd H low J (fun j hj=>S.le_max' j hj) (by omega)).2 this

#print axioms limit
#print axioms inner_limit

end Peaks

end Depth

end Torus.Pencil.Arbor
