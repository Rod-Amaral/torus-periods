import TorusFiveArborPeaksEnd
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
theorem atEnd (H:Feasible p (a+1) n z)
    (low:Marked p a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n) (count:k+S.card=D+1) (ka:k≤a):
    ∃m w,Reduction p a n (D+1) k z m w:=by
  have C:steps (flags S) (D+1)=k:=Nat.add_right_cancel ((flag_sum le).trans count.symm)
  rw [←C]
  apply restart (.inr (by omega)) H _ _ (by simp [flags,endpt]) (by omega)
  · intro j _;unfold flags;split <;>decide
  intro i _ h
  have I:i∈S:=by by_contra v;simp [flags,v] at h
  rcases low _ I with L|⟨U,V,W⟩
  · exact .inl L
  exact .inr ⟨U,by simp [flags,V],W⟩

theorem binaryPrice (H:Feasible 2 (a+1) n z)
    (low:Marked 2 a z S) (endpt:D∈S) (le:∀j∈S,j≤D)
    (room:D+(a+1)<n):
    2*(a+1)+S.card≤n+1:=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le' (show S.card≤D+1 by
    have V:=flag_sum le;omega)
  by_cases K:k<a
  · obtain ⟨m,w,Y⟩:=atEnd H low endpt le room E.symm K.le
    have A:=Y.graph.index_le (by omega:1<a-k+1)
    rw [heightIndex,formula_binary _ (by omega),Nat.factorization_pow_self Nat.prime_two] at A
    have:=Y.cost
    omega
  omega

theorem binaryBound (ha:0<a) (H:Feasible 2 (a+1) n z)
    (low:Marked 2 a z S) (room:∀j∈S,j+(a+1)<n):
    2*(a+1)+S.card≤n+1:=by
  rcases S.eq_empty_or_nonempty with h|h
  · have A:=H.index_le (by omega:1<a+1)
    rw [heightIndex,formula_binary _ (by omega),Nat.factorization_pow_self Nat.prime_two] at A
    rw [h,card_empty];omega
  have J:=S.max'_mem h
  exact binaryPrice H low J (fun j hj=>S.le_max' j hj) (room _ J)

theorem allPrimes (H:Feasible p (a+1) n z):
    a+1≤(good p a n z).card + if p=2 then 1 else 0:=by
  by_cases e:p=2
  · subst p
    rw [ite_eq_left rfl]
    by_cases J:a=0
    · omega
    let R:=range (n-(a+1))
    let S:=R.filter (fun j=>¬Strong 2 a j z)
    have L:=binaryBound (S:=S) (by omega) H (fun j h=>.inl (weak_iff.mpr (mem_filter.mp h).2))
      (fun j h=>by have:=mem_range.mp (mem_filter.mp h).1;omega)
    have E:(good 2 a n z).card+S.card=R.card:=card_filter_add_card_filter_not ..
    unfold R at E
    rw [card_range] at E
    omega
  rw [ite_eq_right e,Nat.add_zero]
  exact peak_count (by have:=(prime p).two_le;omega) H

#print axioms atEnd
#print axioms binaryBound
#print axioms allPrimes

end Peaks

end Depth

end Torus.Pencil.Arbor
