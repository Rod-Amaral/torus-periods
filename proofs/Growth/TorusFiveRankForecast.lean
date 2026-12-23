import TorusFiveRankRelative
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem clear.largest (h:clear s (k+2) m) (room:(k+1)*(D+2)≤s) :
    ∃ r p:ℕ, m=r*p ∧ p.Prime ∧ 43+s<r ∧ r^D<p ∧
      m^(k+3) ≤ r^(k+2)*exactFormula m ∧ r*exactFormula m ≤ 2*m^(k+3):=by
  obtain ⟨S,sz,g,e⟩:=h
  have ne:S.Nonempty:=card_pos.mp (by omega)
  let p:=S.max' ne
  have z:p∈S:=max'_mem _ _
  have most:∀q∈S,q≤p:=fun _ v=>le_max' _ _ v
  let T:=S.erase p
  let r:=∏q∈T,q
  have rep:m=r*p:=by
    rw [e,mul_comm r p]
    exact (mul_prod_erase S (fun x=>x) z).symm
  have ht:T.card=k+1:=by unfold T;rw [card_erase_of_mem z];omega
  have a:apart s T:=g.sub (erase_subset _ _)
  have size:43+s<r:=a.big (card_pos.mp (by omega))
  have gap:r^(D+2)<p:=g.room z most (by change T.card*(D+2)≤s;rwa [ht])
  have large:12*r+4≤p:=by
    have gg: r^2<p:=(Nat.pow_le_pow_right (by omega:0<r) (by omega:2≤D+2)).trans_lt gap
    nlinarith
  have prime:=(g.1 _ z).1
  refine ⟨r,p,rep,prime,size,(Nat.pow_le_pow_right (by omega:0<r) (by omega:D≤D+2)).trans_lt gap,?_⟩
  rw [rep]
  exact relative a rfl ht prime large

def prediction (k d m:ℕ) : Prop :=
  1<m ∧ firstFull m=m^2 ∧ (∀n:ℕ,0<n → (HasSet m n (2*m) ↔ m^2∣n)) ∧
  exponent m=k+1 ∧ d*exactFormula m<m^(k+1) ∧ m^((k+1)*d)<m*exactFormula m^d

theorem clear.predict (h:clear s (k+2) m) (hd:0<d)
    (len:2*(k+2)≤s) (enough:2*d≤s)
    (room:(k+1)*((k+2)*d+2)≤s) : prediction (k+2) d m:=by
  obtain ⟨r,p,rep,pp,high,gap,l,u⟩:=h.largest room
  have pm:1<m:=by rw [rep];exact pp.one_lt.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have pos:0<exactFormula m:=(formula_period _ pm).1.1.1
  have less:d*exactFormula m<m^(k+3):=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    rw [←mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (by omega) pos).trans_le u
  have more:m^((k+3)*d)<m*exactFormula m^d:=by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left l d).trans_lt
    rw [mul_pow,←pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (gap.trans_le (show p≤m by rw [rep];exact Nat.le_mul_of_pos_left _ (by omega))) (Nat.pow_pos pos)
  have top:exactFormula m≤m^(k+3):=(Nat.le_mul_of_pos_left _ hd).trans less.le
  have bottom:m^(k+2)<exactFormula m:=by
    by_contra! fail
    apply more.not_ge
    apply (Nat.mul_le_mul_left m (Nat.pow_le_pow_left fail d)).trans
    rw [←pow_mul,←pow_succ']
    apply Nat.pow_le_pow_right (by omega)
    rw [show (k+3)*d=(k+2)*d+d by ring]
    omega
  have ix:exponent m=k+3:=by
    apply le_antisymm ((Nat.clog_le_iff_le_pow pm).mpr top)
    by_contra! no
    exact bottom.not_ge ((Nat.clog_le_iff_le_pow pm).mp (Nat.le_of_lt_succ no))
  exact ⟨pm,(h.full len pm).1,(h.full len pm).2,ix,less,more⟩

#print axioms clear.predict

end Torus.Distribution.Rank
