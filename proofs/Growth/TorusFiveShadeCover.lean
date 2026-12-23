import TorusFiveShadeSparse
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {f:ℕ→ZMod 3} {c:ZMod 3}

def offOne (a:ℕ) (f:ℕ→T) (c:T) :=
  ∃i j:T,∀l t:T,(l,t)≠(i,j)→∀x<3^a,f (put l (put t x))=c

theorem Block.base (P:Block a b z) (v:Tint 3 (a+4) 1 z f) :
    ∃ c:T,offOne (a+2) f c := by
  obtain ⟨i,j,c,e⟩:=P.sparse
  let s:=i+1
  have si:s≠i:=by simp [s]
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+2)
  have E (l t:T) (ne:(l,t)≠(i,j)) (x:ℕ) :
      z (put l (put t x))≡(root 3 z 0).val+3*(c.val:ℤ) [ZMOD 9]:=by
    have M:root 3 z l=root 3 z 0:=Classical.byContradiction fun g=>P.flat ⟨l,0,g⟩
    have w:child z l (put t x)≡c.val [ZMOD (3:ℕ)] := by
      rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub P.ok.lip l),Int.cast_natCast,
        ZMod.natCast_zmod_val]
      exact e l t ne
    rw [digit_div P.ok.lip l,M]
    exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) w).add_left _)
  refine ⟨f (put s (put (0:T) 0)),i,j,?_⟩
  intro l t ne x hx
  exact (v.diff (put_lt l (put_lt t hx)) (put_lt s (put_lt (0:T) pos))).mpr (Int.modEq_iff_dvd.mp
    ((E l t ne x).trans (E s 0 (by simp [si]) 0).symm))

theorem groupStep (a:ℕ) (f:ℕ→T) (c:T) :
    groupSize 3 (a+1) f c=∑i:T,groupSize 3 a (f ∘ put i) c := by
  unfold groupSize
  simp only [card_filter]
  rw [sum_digits];rfl

theorem offOne.vote (u:offOne a f c) :
    8*3^a≤groupSize 3 (a+2) f c ∧ Canopy 3 c (a+2) f := by
  obtain ⟨i,j,E⟩:=u
  have sol (l:T) (li:l≠i) : Solid 3 (a+1) (f ∘ put l) c:=by
    intro x hx
    obtain ⟨t,y,hy,rfl⟩:=breakdown hx
    exact E l t (by simp [li]) y hy
  have high (l:T) (li:l≠i) : groupSize 3 (a+1) (f ∘ put l) c=3^(a+1):=by
    rw [groupSize,filter_true_of_mem (fun x hx=>sol l li x (mem_range.mp hx)),card_range]
  have low:2*3^a≤groupSize 3 (a+1) (f ∘ put i) c:=by
    have eq (k:T) (kj:k≠j):groupSize 3 a (f ∘ put i ∘ put k) c=3^a:=by
      simp only [groupSize,Function.comp_apply]
      rw [filter_true_of_mem (fun x hx=>E i k (by simp [kj]) x (mem_range.mp hx)),card_range]
    rw [groupStep,neighbors j]
    change _≤groupSize 3 a (f ∘ put i ∘ put j) c+
      groupSize 3 a (f ∘ put i ∘ put (j+1)) c+groupSize 3 a (f ∘ put i ∘ put (j-1)) c
    rw [eq (j+1) (by simp),eq (j-1) (by simp)]
    omega
  constructor
  · rw [groupStep,neighbors i,high (i+1) (by simp),high (i-1) (by simp),pow_succ' 3 a]
    omega
  apply Canopy.step _ (i+1) (Canopy.base (sol _ (by simp)))
  intro l
  by_cases li:l=i
  · subst l
    unfold Majority
    rw [pow_succ']
    have:=Nat.pow_pos (prime 3).pos (n:=a)
    omega
  exact (sol l li).many

#print axioms Block.base
#print axioms offOne.vote

end Torus.Pencil.Trio.Deeper
