import TorusFiveArborOrderEvery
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

def Skipped (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (S:Finset ℕ):Prop:=
  ∀d∈S,Miss p a d z ∨ (0<d ∧ d-1∈S ∧ Room p a d z)



theorem removeLevels (H:Feasible p (a+1) n z)
    (low:Skipped p a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n) (count:k+S.card=D+1) (ka:k≤a):
    ∃m w,Reduction p a n (D+1) k z m w:=by
  have C:steps (flags S) (D+1)=k:=Nat.add_right_cancel ((flag_sum le).trans count.symm)
  rw [←C]
  apply across (.inr (by omega)) H _ _ (by simp [flags,endpt]) (by omega)
  · intro j _;unfold flags;split <;>decide
  intro i _ h
  have I:i∈S:=by by_contra v;simp [flags,v] at h
  rcases low _ I with L|⟨U,V,W⟩
  · exact .inl L
  exact .inr ⟨U,by simp [flags,V],W⟩


theorem remaining (odd:2<p) (H:Feasible p (a+1) n z)
    (low:Skipped p a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n) (count:k+S.card=D+1) (ka:k≤a):
    heightIndex p (a-k+1)+(D+1+k)≤n:=by
  obtain ⟨m,w,Y⟩:=removeLevels H low endpt le room count ka
  have E:=(feasible_iff (show 0<a-k+1 by omega)
    (Y.graph.high_odd odd).le).mp ⟨w,Y.graph⟩
  exact (Nat.add_le_add_right E _).trans_eq Y.cost

theorem limits (odd:2<p) (H:Feasible p (a+1) n z)
    (low:Skipped p a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n):
    2*(a+1)+S.card≤n ∧ (D+(a+1)+2<n → 2*(a+1)+S.card<n):=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le' (show S.card≤D+1 by
    have V:=flag_sum le;omega)
  by_cases K:k≤a
  · have Z:=remaining odd H low endpt le room E.symm K
    have Y:=base p odd (a-k)
    refine ⟨by omega,?_⟩
    intro W
    by_cases J:k=a
    · omega
    have:=odd_index (by omega:1<a-k+1) odd
    omega
  omega

#print axioms removeLevels
#print axioms remaining
#print axioms limits

end Orders

end Depth

end Torus.Pencil.Arbor
