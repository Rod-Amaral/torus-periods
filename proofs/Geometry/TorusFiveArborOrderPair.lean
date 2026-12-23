import TorusFiveArborOrderRound
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
variable {S:Finset ℕ}
theorem inner_price (odd:2<p) (ha:0<a) (H:Feasible p (a+1) n z)
    (low:Skipped p a z S) (room:∀j∈S,j+(a+1)+2<n):
    2*(a+1)+S.card<n:=by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.add_zero]
    exact (odd_index (by omega:1<a+1) odd).trans ((feasible_iff (by omega:0<a+1)
      (H.high_odd odd).le).mp ⟨z,H⟩)
  have J:=S.max'_mem h
  have:=room _ J
  exact (limits odd H low J (fun j hj=>S.le_max' j hj) (by omega)).2 this



theorem fullSuccessor (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (low:Miss p a d z) (le:d<a):Maximal p a (d+1) z:=by
  rw [maximal_iff H]
  intro L
  let S:Finset ℕ:={d,d+1}
  have T:S.card=2:=by simp [S]
  have V:Skipped p a z S:=by
    intro i h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl low
    exact .inr ⟨by omega,by simp [S],L⟩
  have K:=inner_price odd ha H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega


theorem doubles (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (ne:d≠e) (de:d≤a) (ee:e≤a):
    (∃J,Peak p (a+1) J d z) ∨ ∃J,Peak p (a+1) J e z:=by
  by_contra! L
  let S:Finset ℕ:={d,e}
  have T:S.card=2:=by simp [S,ne]
  have V:Skipped p a z S:=by
    intro j h
    left
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact L.1
    exact L.2
  have X:=inner_price odd ha H V (by
    intro j h
    simp only [S,mem_insert,mem_singleton] at h
    omega)
  omega

theorem twoEnd (odd:2<p) (H:Feasible p (a+1) (2*(a+1)+2) z)
    (de:d≤a) (A:Miss p a d z) (B:Miss p a (a+1) z):Packed p a (a+2) z:=by
  have Q:Skipped p a z {d,a+1}:=by
    intro j h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl A
    exact .inl B
  obtain ⟨m,w,Y⟩:=removeLevels (k:=a) (D:=a+1) H Q (by simp) (by simp;omega)
    (by omega) (by simp [show d≠a+1 by omega]) (by omega)
  have V:m=2:=by have:=Y.cost;omega
  subst m
  rw [show 2*(a+1)+2=2+(a+2+a) by omega] at Y H
  exact packed odd H Y

#print axioms doubles
#print axioms twoEnd

end Orders

end Depth

end Torus.Pencil.Arbor
