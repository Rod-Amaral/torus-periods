import TorusFiveShadeCover
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {f:ℕ→ZMod 3} {c:ZMod 3}

def sparseTree (a:ℕ) : ℕ→(ℕ→T)→T→Prop
  | 0,f,c=>offOne a f c
  | d+1,f,c=>∀i:T,sparseTree a d (f ∘ put i) c

theorem sparseTree.vote (u:sparseTree a d f c) :
    8*3^(a+d)≤groupSize 3 (a+d+2) f c ∧ Canopy 3 c (a+d+2) f := by
  induction d generalizing f with
  | zero=>exact offOne.vote u
  | succ d ih=>
    have h (i:T):=ih (u i)
    constructor
    · rw [show a+d.succ+2=a+d+2+1 from rfl,groupStep,neighbors (0:T),
        show a+d.succ=a+d+1 from rfl,pow_succ']
      have:=(h 0).1
      have:=(h (0+1)).1
      have:=(h (0-1)).1
      omega
    exact Canopy.step (fun i=>(h i).2.many) 0 (h 0).2

theorem sparseTree.near (u:sparseTree a d f c) : Near 3 (a+d+2) f c := by
  have:=u.vote.1
  unfold Near
  rw [pow_succ' 3 (a+d+1),pow_succ' 3 (a+d)]
  omega

variable {A N:ℕ} {Z:ℕ→ℤ}

theorem shade (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (u:Below 3 A N Z (a+d+4) (b+5+(a+d)) z) (hb:2≤b)
    (live:¬Quiet 3 (a+d+4) z) (B:Prefix 3 (a+d+4) (d+1) z)
    (v:Tint 3 (a+d+4) (d+1) z f) (w:Leftover (a+d) b z) :
    ∃ c:T,sparseTree (a+2) d f c := by
  induction d generalizing z f with
  | zero=>
    have P:Block a b z:=⟨u.valid h,hb,B.flat,u.no_exit (by decide) h le live B.flat,w⟩
    exact P.base v
  | succ d ih=>
    have H:=u.valid h
    have g:=u.no_exit (by decide) h le live B.flat
    choose L occ using fun i:T=>ih (u.branch i) (g i) (lower_prefix H.lip B i)
      (v.down H.lip i) (w.move H.lip (B.lower (by omega)) i)
    refine ⟨L 0,?_⟩
    rw [sparseTree]
    intro i
    have a1:Near 3 (a+d+4) (f ∘ put i) (L i):=by
      rw [show a+d+4=a+2+d+2 by omega]
      exact (occ i).near
    have a2:Canopy 3 (L 0) (a+d+4) (f ∘ put (0:T)):=by
      rw [show a+d+4=a+2+d+2 by omega]
      exact (occ 0).vote.2
    have e:=v.same_near (a:=a+d+3) (n:=b+5+(a+d)) (by decide) h le u (g 0) (by omega) a1 a2
    rw [←e]
    exact occ i
#print axioms shade

end Torus.Pencil.Trio.Deeper
