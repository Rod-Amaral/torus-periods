import TorusFiveThirdAll
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

def Rounded (a:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+3),
    106*3^(a+2) ≤ 27*(early (a+3) z x + load (a+3) 2 (1:T) z x + load (a+3) 2 (2:T) z x)

theorem Rounded.move (u:Rounded (a+1) z) (hz:Lip 3 z)
    (B:Prefix 3 (a+4) 3 z) (i:T) : Rounded a (child z i) := by
  intro x hx
  have g:=u _ (put_lt i hx)
  rw [show a+1+3=a+4 from rfl,show a+1+2=a+3 from rfl,
    steps hz (B.lower (by decide:2≤3)) i hx,in_prefix hz B i hx (by decide:(1:T)≠0),
    in_prefix hz B i hx (by decide:(2:T)≠0),pow_succ' 3 (a+2)] at g
  omega


theorem Core.round (g:Core A N Z a n z) (b:Rounded a z) : False := by
  induction a generalizing z with
  | zero=>
    apply g.impossible
    intro x hx
    have:=b _ hx
    norm_num at this ⊢
    omega
  | succ a ih=>
    exact ih (g.move 0) (b.move (g.sub.valid g.top).lip (g.long.lower (by omega)) 0)

theorem narrow_cap (v:Tint 3 (a+4) d z f) (p:Prefix 3 (a+4) d z)
    (hx:x<3^(a+3)) (ex:f (put i x)=c)
    (g:∀l:T,26*3^a≤groupSize 3 (a+3) (f ∘ put l) c) :
    cross (a+3) d 1 z i x+cross (a+3) d 2 z i x ≤ 2*3^a := by
  have b (l:T) (li:l≠i) : mass 3 (a+3) d z i x 1 l + mass 3 (a+3) d z i x 2 l ≤ 3^a:=by
    have q:=adjacent_mass v p hx ex li
    rw [pow_succ' 3 (a+2),pow_succ' 3 (a+1),pow_succ' 3 a] at q
    have:=g l
    omega
  have empty (r:T):mass 3 (a+3) d z i x r i=0:=by simp [mass]
  change (∑ l:T,mass 3 (a+3) d z i x 1 l)+(∑ l:T,mass 3 (a+3) d z i x 2 l)≤_
  rw [neighbors i,neighbors i,empty,empty]
  have:=b (i+1) (by simp)
  have:=b (i-1) (by simp)
  omega


#print axioms Core.round
#print axioms narrow_cap

end Torus.Pencil.Trio.Deeper
