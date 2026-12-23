import TorusFiveArborOrderStrip
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
/-- Each qualifying level is witnessed by pairs of exactly one input order,
    with all anchors in the same class. -/
theorem everyLevel (H:Feasible p (a+1) n z) (room:D<a)
    (small:n≤heightIndex p (a+1-D)+2*D):∃J,Peak p (a+1) J D z:=by
  by_contra! L
  have K:2<p ∨ D+1+a≤n:=by
    by_cases h:2<p
    · exact .inl h
    have e:p=2:=by have:=(prime p).two_le;omega
    subst p
    have R:=H.index_le (by omega)
    rw [heightIndex,formula_binary _ (by omega),Nat.factorization_pow_self Nat.prime_two] at R
    omega
  obtain ⟨m,w,T⟩:=Miss.strip K H L room.le
  have E:=T.graph.index_le (by omega)
  rw [show a-D+1=a+1-D by omega] at E
  have:=T.cost
  omega

def Allow (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (g:ℕ→ℕ) (i:ℕ):Prop:=
  Miss p a i z ∨ (0< i ∧ g (i-1)=0 ∧ Room p a i z)

theorem propagate {m:ℕ} (R:Reduction p a n D k z m w) (P:Allow p a z g (D+d)):
    Allow p (a-k) w (fun x=>g (D+x)) d:=by
  rcases P with A|⟨_,L,M⟩
  · exact .inl (A.later R)
  have U:=R.roomAt M
  by_cases e:d=0
  · subst d;exact .inl (weaker (weak_zero R.graph U))
  exact .inr ⟨by omega,by rw [show D+d-1=D+(d-1) by omega] at L;exact L,U⟩

theorem across (safe:2<p ∨ D+1+a≤n) (H:Feasible p (a+1) n z)
    (lim:∀i≤D,g i≤1) (mark:∀i≤D,g i=0 → Allow p a z g i)
    (last:g D=0) (room:steps g (D+1)≤a):
    ∃m w,Reduction p a n (D+1) (steps g (D+1)) z m w:=by
  induction D using Nat.strong_induction_on generalizing g a n z with
  | ind D ih=>
    have Ex:∃t,g t=0:=⟨D,last⟩
    let t:=Nat.find Ex
    have td:t≤D:=Nat.find_min' Ex last
    have early (i:ℕ) (h:i<t):g i≠0:=Nat.find_min Ex h
    have U:g t=0:=Nat.find_spec Ex
    have W:Miss p a t z:=(mark t td U).resolve_right (fun L=>early _ (by have:=L.1;omega) L.2.1)
    have K:steps g (t+1)≤a:=le_trans (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ td))) room
    have G₀:steps g (t+1)=t:=by
      rw [steps_start,U,add_zero]
      intro i hi
      have:=early i hi;have:=lim i (by omega);omega
    have J:=W.strip (by omega) H (by omega)
    obtain ⟨m,w,X⟩:=J
    have X:Reduction p a n (t+1) (steps g (t+1)) z m w:=by rwa [G₀]
    rcases td.eq_or_lt with rfl|e
    · exact ⟨m,w,X⟩
    let j:=D-(t+1)
    have E:D=t+1+j:=by unfold j;omega
    have G:steps g (D+1)=steps g (t+1)+steps (fun x=>g (t+1+x)) (j+1):=by
      rw [←steps_shift,←add_assoc,←E]
    have L:steps (fun x=>g (t+1+x)) (j+1)≤a-steps g (t+1):=by omega
    obtain ⟨m',v,Y⟩:=ih j (by omega) (by have:=X.cost;have:=X.room;omega) X.graph
      (fun i h=>lim _ (by omega:t+1+i≤D))
      (fun i h M=>propagate X (mark _ (by omega) M))
      (by rwa [←E]) L
    refine ⟨m',v,?_⟩
    rw [G,show D+1=t+1+(j+1) by omega]
    exact X.link Y



#print axioms everyLevel
#print axioms across

end Orders

end Depth

end Torus.Pencil.Arbor
