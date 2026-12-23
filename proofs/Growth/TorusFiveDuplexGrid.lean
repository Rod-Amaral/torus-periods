import TorusFiveDuplexPrice
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable (G:Grid n z)
include G

theorem Grid.first (i:T) : ¬Active (root 3 (child z i)):=(lower_prefix G.ok.lip G.pre i).flat

theorem Grid.cross (i j k l s r:T) (li:l≠i) (si:s≠i) (sl:s≠l) :
    cross 2 2 r z i (put j k.val)=
    countC z l (color (child z i) j k+r*(l-i))+
    countC z s (color (child z i) j k+r*(s-i)):=by
  have E (l:T) (ne:l≠i):
      (∑ y∈range (3^2),if l≠i ∧ matchAt 3 2 0 r ((put l y:ℤ)-put i (put j k.val))
        (z (put l y)-z (put i (put j k.val))) then 1 else 0)=
        countC z l (color (child z i) j k+r*(l-i)):=by
    rw [sum_digits 3 1]
    simp_rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      match_three G.ok.lip G.pre.flat G.pre,countC]
  rw [Tree.cross,three i l s li.symm si.symm sl.symm,sum_insert (by simp [li.symm,si.symm]),
    sum_insert (by simp [sl.symm]),sum_singleton,E l li,E s si]
  simp


theorem Grid.sum (i j k r:T) :
    load 3 2 r z (put i (put j k.val))=
    levels (countC z) i (color (child z i) j k) r+3*load 2 2 r (child z i) (put j k.val):=by
  rw [load_step G.ok.lip,G.cross _ _ _ (i+1) (i-1) r (by simp) (by simp) ((by decide:∀i:T,i-1≠i+1) i)]
  simp [levels,sub_eq_add_neg]

omit G in
theorem seen (u:0<countC z i c) : ∃j k:T,color (child z i) j k=c:=by
  by_contra! h
  simp [countC,h] at u

theorem Grid.low (e:color (child z i) j k=c) (nr:r≠0) :
    levels (countC z) i c r +3*load 2 2 r (child z i) (put j k.val)≤9:=by
  have g:=load_any (d:=2) G.ok.free (put_lt i (put_lt j (val_lt k))) nr
  rw [G.sum,e] at g
  exact g

theorem Grid.upper (i c:T) (u:0<countC z i c) (nr:r≠0) :
    levels (countC z) i c r≤9:=by
  obtain ⟨j,k,e⟩:=seen u
  have:=G.low e nr
  omega

theorem Grid.leader (e:color (child z i) j k=c) (_nr:r≠0)
    (w:load 2 2 r (child z i) (put j k.val)=0)
    (u:gap 3 2 r z (put i (put j k.val))=0)
    (l v:T) (p:0<countC z l v) : levels (countC z) l v r≤levels (countC z) i c r:=by
  obtain ⟨a,b,t⟩:=seen p
  have g:=le_gap (put_lt l (put_lt a (val_lt b))) (G.pre _
    (put_lt i (put_lt j (val_lt k))) _ (put_lt l (put_lt a (val_lt b)))) r
  rw [G.sum,G.sum,t,e,w,u] at g
  omega

#print axioms Grid.leader

end Torus.Pencil.Trio.Deeper
