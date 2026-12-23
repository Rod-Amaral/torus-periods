import TorusFiveArborPeaksRestart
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
def Marked (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (S:Finset ℕ):Prop:=
  ∀d∈S,Weak p a d z ∨ (0<d ∧ d-1∈S ∧ Room p a d z)

theorem roomSizes (odd:2<p) (H:Feasible p (a+1) n z)
    (low:Marked p a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n):
    2*(a+1)+S.card≤n ∧ (D+(a+1)+2<n → 2*(a+1)+S.card<n):=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le' (show S.card≤D+1 by
    have V:=flag_sum le;omega)
  by_cases K:k≤a
  · have C:steps (flags S) (D+1)=k:=Nat.add_right_cancel ((flag_sum le).trans E)
    have Z:=restart_cost (g:=flags S) (D:=D) odd H (by intro i _;unfold flags;split <;>decide)
      (by
        intro i _ h
        have I:i∈S:=by by_contra v;simp [flags,v] at h
        rcases low _ I with L|⟨U,V,W⟩
        · exact .inl L
        exact .inr ⟨U,by simp [flags,V],W⟩)
      (by simp [flags,endpt]) (by omega)
    rw [C] at Z
    have Y:=base p odd (a-k)
    refine ⟨by omega,?_⟩
    intro W
    by_cases J:k=a
    · omega
    have:=odd_index (by omega:1<a-k+1) odd
    omega
  omega

theorem price (odd:2<p) (H:Feasible p (a+1) n z)
    (low:Marked p a z S) (room:∀j∈S,j+(a+1)<n):
    2*(a+1)+S.card≤n:=by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.add_zero]
    exact (base p odd a).trans ((feasible_iff (by omega:0<a+1)
      (H.high_odd odd).le).mp ⟨z,H⟩)
  have J:=S.max'_mem h
  exact (roomSizes odd H low J (fun j hj=>S.le_max' j hj) (room _ J)).1

theorem inner_price (odd:2<p) (ha:0<a) (H:Feasible p (a+1) n z)
    (low:Marked p a z S) (room:∀j∈S,j+(a+1)+2<n):
    2*(a+1)+S.card<n:=by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.add_zero]
    exact (odd_index (by omega:1<a+1) odd).trans ((feasible_iff (by omega:0<a+1)
      (H.high_odd odd).le).mp ⟨z,H⟩)
  have J:=S.max'_mem h
  have:=room _ J
  exact (roomSizes odd H low J (fun j hj=>S.le_max' j hj) (by omega)).2 this


#print axioms price
#print axioms inner_price

end Peaks

end Depth

end Torus.Pencil.Arbor
