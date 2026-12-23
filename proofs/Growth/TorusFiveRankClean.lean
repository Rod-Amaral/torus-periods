import TorusFiveRankBand
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

def apart (s:ℕ) (S:Finset ℕ) :=
  (∀p∈S,p.Prime ∧ 43+s<p) ∧ ∀p∈S,∀q∈S,p<q→p^s<q

def clear (s k m:ℕ) := ∃ S:Finset ℕ,S.card=k ∧ apart s S ∧ m=∏p∈S,p

def couples (s N:ℕ) : ℕ→Finset ℕ
  | 0 => ∅
  | k+1 => join (near s N) (packs N k)

def defects (s Y N k:ℕ) := join (fault s Y N) (packs N k) ∪ couples s N k

theorem defects_cost (hy:1<Y) (h:N≤Y^B) (le:N≤scaleTop t) (s k:ℕ) :
    Cost (defects s Y N k) (((2+(43+s))+2*B+2*s)*(rate t+2)^k):=by
  rw [add_mul _ (2*s),mul_comm ((2+(43+s))+2*B)]
  apply Cost.add ((fault_cost hy h).combine (packs_cost le k))
  cases k with
  | zero => intro X; simp [couples,mass]
  | succ k =>
    apply ((near_cost le s).combine (packs_cost le k)).raise
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left ((rate t+2)^k*(2*s)) (Nat.le_add_right (rate t) 2)]

theorem unmarked {f:ℕ→ℕ} (size:S.card=k+1)
    (data:∀q∈S,q.Prime ∧ 0<f q ∧ q^f q≤N)
    (no:(∏q∈S,q^f q)∉defects s Y N k) :
    (∀q∈S,f q=1 ∧ q≤Y) ∧ apart s S:=by
  have fac:∀q∈S,q^f q∈factors N:=by
    intro q hq
    obtain ⟨pq,pos,le⟩:=data q hq
    by_cases w:f q=1
    · rw [w,pow_one] at le ⊢
      exact mem_union_left _ (up_iff.mpr ⟨pq,le⟩)
    exact mem_union_right _ (mem_repeated pq.two_le (by omega) le)
  have simple (q:ℕ) (hq:q∈S) : f q=1 ∧ q≤Y ∧ 43+s<q:=by
    have ban:q^f q∉fault s Y N:=by
      intro bad
      apply no
      rw [←mul_prod_erase _ _ hq]
      have g:=prod_mem (f:=fun a=>a^f a) (S:=S.erase q) (fun _ z=>fac _ (mem_of_mem_erase z))
      rw [card_erase_of_mem hq,size,Nat.add_sub_cancel] at g
      exact mem_union_left _ (mem_join bad g)
    obtain ⟨pr,_,le⟩:=data q hq
    have one:f q=1:=by
      by_contra v
      have z:0<f q:=(data q hq).2.1
      exact ban (mem_union_left _ (mem_union_left _ (mem_repeated pr.two_le (by omega) le)))
    rw [one,pow_one] at le ban
    refine ⟨one,le_of_not_gt (fun z=>ban (mem_union_right _ (mem_filter.mpr
      ⟨up_iff.mpr ⟨pr,le⟩,z⟩))),lt_of_not_ge (fun z=>ban (mem_union_left _
      (mem_union_right _ (mem_upto.mpr ⟨pr.pos,z⟩))))⟩
  refine ⟨fun q h=>⟨(simple q h).1,(simple q h).2.1⟩,fun q h=>⟨(data q h).1,(simple q h).2.2⟩,?_⟩
  intro q hq r hr lt
  have inc:r∈S.erase q:=mem_erase.mpr ⟨lt.ne',hr⟩
  have pos:=card_pos.mpr (show (S.erase q).Nonempty from ⟨r,inc⟩)
  rw [card_erase_of_mem hq,size,Nat.add_sub_cancel] at pos
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_contra! fail
  apply no
  rw [←mul_prod_erase _ _ hq,←mul_prod_erase _ _ inc,←mul_assoc,
    (simple q hq).1,(simple r hr).1,pow_one,pow_one]
  have g:=prod_mem (f:=fun a=>a^f a) (S:=(S.erase q).erase r)
    (fun _ z=>fac _ (mem_of_mem_erase (mem_of_mem_erase z)))
  rw [card_erase_of_mem inc,card_erase_of_mem hq,size,Nat.add_sub_cancel,show j.succ-1=j by omega] at g
  have l: q≤N:=by simpa only [(simple q hq).1,pow_one] using (data _ hq).2.2
  have pair:q*r∈near s N:=mem_across (f:=fun i=>band i (i^s))
    (up_iff.mpr ⟨(data _ hq).1,l⟩) (mem_filter.mpr ⟨up_iff.mpr ⟨(data _ hr).1,fail⟩,lt⟩)
  exact mem_union_right _ (mem_join pair g)

#print axioms unmarked

end Torus.Distribution.Rank
