import TorusFiveArborPeaksPass
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

theorem restart (safe:2<p ∨ D+1+a≤n) (H:Feasible p (a+1) n z)
    (lim:∀i≤D,g i≤1) (mark:∀i≤D,g i=0 → Pass p a z g i)
    (last:g D=0) (room:steps g (D+1)≤a):
    ∃m w,Reduction p a n (D+1) (steps g (D+1)) z m w:=by
  induction D using Nat.strong_induction_on generalizing g a n z with
  | ind D ih=>
    have Ex:∃t,g t=0:=⟨D,last⟩
    let t:=Nat.find Ex
    have td:t≤D:=Nat.find_min' Ex last
    have early (i:ℕ) (h:i<t):g i≠0:=Nat.find_min Ex h
    have U:g t=0:=Nat.find_spec Ex
    have W:Weak p a t z:=(mark t td U).resolve_right (fun L=>early _ (by have:=L.1;omega) L.2.1)
    have K:steps g (t+1)≤a:=le_trans (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ td))) room
    have M:∀i≤t,g i=0 → Weak p a i z:=by
      intro i h G
      by_cases it:i=t
      · rwa [it]
      exact False.elim (early i (by omega) G)
    obtain ⟨m,w,X⟩:=combined (by omega) H (fun i h=>lim i (h.trans td)) M U K
    rcases td.eq_or_lt with rfl|e
    · exact ⟨m,w,X⟩
    let j:=D-(t+1)
    have E:D=t+1+j:=by unfold j;omega
    have G:steps g (D+1)=steps g (t+1)+steps (fun x=>g (t+1+x)) (j+1):=by
      rw [←steps_shift,←add_assoc,←E]
    have L:steps (fun x=>g (t+1+x)) (j+1)≤a-steps g (t+1):=by omega
    obtain ⟨m',v,Y⟩:=ih j (by omega) (by have:=X.cost;have:=X.room;omega) X.graph
      (fun i h=>lim _ (by omega:t+1+i≤D))
      (fun i h M=>X.pass (mark _ (by omega) M))
      (by rwa [←E]) L
    refine ⟨m',v,?_⟩
    rw [G,show D+1=t+1+(j+1) by omega]
    exact X.link Y

theorem restart_cost (odd:2<p) (H:Feasible p (a+1) n z)
    (lim:∀i≤D,g i≤1) (mark:∀i≤D,g i=0 → Pass p a z g i)
    (last:g D=0) (room:steps g (D+1)≤a):
    heightIndex p (a-steps g (D+1)+1)+(D+1+steps g (D+1))≤n:=by
  obtain ⟨m,w,Y⟩:=restart (.inl odd) H lim mark last room
  have E:=(feasible_iff (show 0<a-steps g (D+1)+1 by omega)
    (Y.graph.high_odd odd).le).mp ⟨w,Y.graph⟩
  exact (Nat.add_le_add_right E _).trans_eq Y.cost

#print axioms restart
#print axioms restart_cost

end Peaks

end Depth

end Torus.Pencil.Arbor
