import TorusFivePinWeak
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem adjacent_mass (v:Tint 3 (a+1) d z f) (p:Prefix 3 (a+1) d z)
    (hx:x<3^a) (ex:f (put i x)=c) (li:l≠i) :
    mass 3 a d z i x 1 l + mass 3 a d z i x 2 l + groupSize 3 a (f ∘ put l) c ≤ 3^a := by
  unfold mass groupSize
  rw [card_filter,←sum_add_distrib,←sum_add_distrib]
  have s:∑_∈range (3^a),(1:ℕ)=3^a:=by simp
  refine le_trans ?_ s.le
  apply sum_le_sum
  intro t ht
  have H:=put_lt l (mem_range.mp ht)
  have g:=p _ (put_lt i hx) _ H
  simp only [li,ne_eq,not_false_eq_true,true_and,Function.comp_apply]
  by_cases e:f (put l t)=c
  · have D:=(v.diff (put_lt i hx) H).mp (ex.trans e.symm)
    have no (r:T) (nr:r≠0) : ¬matchAt 3 d 0 r ((put l t:ℤ)-put i x)
        (z (put l t)-z (put i x)):=fun w=>(match_fixed nr li w).2 D
    simp [e,no 1 (by decide),no 2 (by decide)]
  simp only [e,↓reduceIte,add_zero,hit_any g]
  split <;> split <;> try decide
  next b w =>
    have:=mul_right_cancel₀ (sub_ne_zero.mpr li) (b.symm.trans w)
    exact False.elim ((by decide:(1:T)≠2) this)

theorem neighbors_cap (v:Tint 3 (a+3) d z f) (p:Prefix 3 (a+3) d z)
    (hx:x<3^(a+2)) (ex:f (put i x)=c)
    (g:∀l:T,8*3^a≤groupSize 3 (a+2) (f ∘ put l) c) :
    cross (a+2) d 1 z i x+cross (a+2) d 2 z i x ≤ 2*3^a := by
  have b (l:T) (li:l≠i) : mass 3 (a+2) d z i x 1 l + mass 3 (a+2) d z i x 2 l ≤ 3^a:=by
    have q:=adjacent_mass v p hx ex li
    rw [pow_succ' 3 (a+1),pow_succ' 3 a] at q
    have:=g l
    omega
  have empty (r:T):mass 3 (a+2) d z i x r i=0:=by simp [mass]
  change (∑ l:T,mass 3 (a+2) d z i x 1 l)+(∑ l:T,mass 3 (a+2) d z i x 2 l)≤_
  rw [neighbors i,neighbors i,empty,empty]
  have:=b (i+1) (by simp)
  have:=b (i-1) (by simp)
  omega

#print axioms neighbors_cap

end Torus.Pencil.Trio.Deeper
