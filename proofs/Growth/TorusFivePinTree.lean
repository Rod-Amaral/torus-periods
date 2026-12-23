import TorusFivePinBasin
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

def narrow (a:ℕ) (f:ℕ→T) (c:T) :=
  ∃i:T,offOne a (f ∘ put i) c ∧ ∀ l:T,l≠i→Solid 3 (a+2) (f ∘ put l) c

theorem Basin.one (P:Basin A N Z a n z) (v:Tint 3 (a+6) 2 z f)
    (m:∀i:T,offOne (a+3) (f ∘ put i) c) : narrow (a+3) f c := by
  by_cases g:∃i:T,¬Solid 3 (a+5) (f ∘ put i) c
  · obtain ⟨i,u⟩:=g
    exact ⟨i,m i,fun _ e=>P.separate v m u e⟩
  push Not at g
  exact ⟨0,m 0,fun l _=>g l⟩

theorem narrow.many (w:narrow a f c) : 26*3^a ≤ groupSize 3 (a+3) f c := by
  obtain ⟨i,u,v⟩:=w
  have E (l:T) (li:l≠i) : groupSize 3 (a+2) (f ∘ put l) c=3^(a+2):=by
    rw [groupSize,filter_true_of_mem (fun _ hx=>v l li _ (mem_range.mp hx)),card_range]
  rw [groupStep,neighbors i,E (i+1) (by simp),E (i-1) (by simp),pow_succ' 3 (a+1),pow_succ' 3 a]
  have:=u.vote.1
  omega

def narrowTree (a:ℕ) : ℕ→(ℕ→T)→T→Prop
  | 0,f,c=>narrow a f c
  | d+1,f,c=>∀i:T,narrowTree a d (f ∘ put i) c

theorem narrowTree.many (w:narrowTree a d f c) : 26*3^(a+d) ≤ groupSize 3 (a+d+3) f c := by
  induction d generalizing f with
  | zero=>exact narrow.many w
  | succ d ih=>
    rw [show a+d.succ+3=a+d+3+1 from rfl,groupStep,neighbors (0:T),
      show a+d.succ=a+d+1 from rfl,pow_succ']
    have:=ih (w 0)
    have:=ih (w (0+1))
    have:=ih (w (0-1))
    omega

theorem trim (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (u:Below 3 A N Z (a+d+6) (n+4+5+(a+d+2)) z)
    (live:¬Quiet 3 (a+d+6) z) (B:Prefix 3 (a+d+6) (d+2) z)
    (v:Tint 3 (a+d+6) (d+2) z f) (w:Leftover (a+d+2) (n+4) z)
    (p:Invoice (a+d) n z) (m:sparseTree (a+3) (d+1) f c) :
    narrowTree (a+3) d f c := by
  induction d generalizing z f with
  | zero=>
    have P:Basin A N Z a n z:=⟨h,le,u,live,B,w,p⟩
    exact P.one v m
  | succ d ih=>
    have H:=u.valid h
    intro i
    exact ih (u.branch i) (u.no_exit (by decide) h le live B.flat i) (lower_prefix H.lip B i)
      (v.down H.lip i) (w.move H.lip (B.lower (by omega)) i)
      (p.move H.lip (B.lower (by omega)) i) (m i)

#print axioms trim

end Torus.Pencil.Trio.Deeper
