import TorusFiveArborLevelDoubleHole
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- Two later witnessed holes, with less than 3/2 of one slot in all
    of the first c levels together. -/
def Scant (p a b c:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∃ x<p^(a+1), 2*(∑ w ∈ range c ×ˢ units p,load (a+1) w.1 w.2 z x)<3*p^a ∧
    ∃ S:Finset (ℕ×ZMod p), S.card=2 ∧
      ∀w∈S,c≤w.1 ∧ w.1≤b ∧ Shield p a w.1 z x w.2

theorem Scant.keep (H:Feasible p (a+2) n z) (P:Prefix p (a+2) c z)
    (w:Scant p a b c (child z i)):Scant p (a+1) b c z:=by
  obtain ⟨x,hx,L,S,C,G⟩:=w
  refine ⟨put i x,put_lt i hx,?_,S,C,
    fun w hw=>⟨(G _ hw).1,(G _ hw).2.1,(G _ hw).2.2.branch H⟩⟩
  have E: (∑ w ∈ range c ×ˢ units p,load (a+2) w.1 w.2 z (put i x))=
      p*(∑ w ∈ range c ×ˢ units p,load (a+1) w.1 w.2 (child z i) x):=by
    rw [mul_sum]
    apply sum_congr rfl
    rintro ⟨d,r⟩ hm
    obtain ⟨e,R⟩:=mem_product.mp hm
    have D:=noDebit (P.lower (Nat.succ_le_of_lt (mem_range.mp e))) hx (mem_units.mp R) i
    change load (a+2) d r z (put i x)=_
    rw [load_step H.lip,D,zero_add]
  rw [E,pow_succ',mul_left_comm 2,mul_left_comm 3]
  exact Nat.mul_lt_mul_of_pos_left L (prime p).pos

theorem Scant.bound (H:Feasible p (a+1) (a+1+(b+1)) z) (low:b+1≤a+1+c)
    (cd:c≤D) (db:D≤b) (N:s≠0) (L:Thin p a D s z)
    (v:Scant p a b c z):False:=by
  obtain ⟨x,hx,E,S,C,G⟩:=v
  let T:=range c ×ˢ units p
  let J:=insert (D,s) S
  have free:(D,s)∉S:=by
    intro m
    obtain ⟨_,_,_,_,y,hy,_,full⟩:=G _ m
    have W:=L y hy
    change load (a+1) D s z y=p^a at full
    omega
  have split:Disjoint T J:=by
    apply disjoint_left.mpr
    intro w h m
    have e:=mem_range.mp (mem_product.mp h).1
    rcases mem_insert.mp m with rfl|u
    · exact cd.not_gt e
    exact (G _ u).1.not_gt e
  have size:T.card=c*(p-1):=by simp [T,units_card]
  have sub:T ∪ J ⊆ Allowed p (b+1):=by
    rintro ⟨d,r⟩ hw
    rcases mem_union.mp hw with h|m
    · obtain ⟨l,u⟩:=mem_product.mp h
      exact allowed_iff.mpr ⟨lt_trans (mem_range.mp l) (by omega),.inl (mem_units.mp u)⟩
    rcases mem_insert.mp m with h|h
    · rw [h];exact allowed_iff.mpr ⟨Nat.lt_succ_of_le db,.inl N⟩
    exact allowed_iff.mpr ⟨Nat.lt_succ_of_le (G _ h).2.1,.inl (G _ h).2.2.1⟩
  let F₀ (w:ℕ×F):=load (a+1) w.1 w.2 z x
  have L₁:2*(∑ w∈T ∪ J,F₀ w)<4*p^a:=by
    rw [sum_union split,show J=insert (D,s) S from rfl,sum_insert free,
      sum_eq_zero (s:=S) (f:=F₀) (fun w hw=>(G _ hw).2.2.2.1)]
    change 2*((∑ w∈T,F₀ w)+(load (a+1) D s z x+0))<_
    change 2*(∑ w∈T,F₀ w)<_ at E
    have:=L x hx
    omega
  have remaining:(Allowed p (b+1) \ (T ∪ J)).card+2≤(a+1)*(p-1):=by
    have e:=card_sdiff_add_card_eq_card sub
    rw [allowed_size (by omega),card_union_of_disjoint split,size,
      show J=insert (D,s) S from rfl,card_insert_of_notMem free,C] at e
    have K:=Nat.mul_le_mul_right (p-1) low
    rw [Nat.add_mul (a+1) c] at K
    unfold J
    omega
  have g : (a+1)*(p-1)*p^a ≤ ∑ t∈Allowed p (b+1),F₀ t:=atom_total H.lip _ _ _
  rw [←sum_sdiff sub] at g
  have e:=sum_le_card_nsmul (Allowed p (b+1) \ (T ∪ J)) F₀ (p^a) (by
    rintro ⟨d,r⟩ hw
    rcases (allowed_iff.mp (mem_sdiff.mp hw).1).2 with nr | hd
    · exact load_any H.free hx nr
    exact top_limit H.free (by omega) hx r)
  rw [smul_eq_mul] at e
  change (∑ w∈Allowed p (b+1) \ (T ∪ J), F₀ w)≤_ at e
  have W:=Nat.mul_le_mul_right (p^a) remaining
  rw [Nat.add_mul] at W
  omega

#print axioms Scant.bound

end Depth

end Torus.Pencil.Arbor
