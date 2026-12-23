import TorusFiveTailJoin
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem Board.down (P:Board A N Z (a+1) n z) (B:Prefix 3 (a+7) 3 z)
    (i:T) : Board A N Z a n (child z i) :=
  ⟨P.top,P.bound,P.sub.branch i,(P.win i).live,lower_prefix P.ok.lip B i,(P.win i).price⟩

theorem Board.third (P:Board A N Z (a+2) n z) (b:Bill (a+2) n 0 z)
    (B:Prefix 3 (a+8) 3 z) (v:Tint 3 (a+8) 3 z f)
    (m:∀i:T,narrow (a+4) (f ∘ put i) c) (g:Cover (a+1) z) :
    Solid 3 (a+8) f c:=by
  have E (i:T):Due a (child z i) (f ∘ put i) c:=by
    intro x hx ex r nr w
    have q:=g.charge P.ok.lip B i hx nr w
    have l:=narrow_cap (a:=a+4) (i:=i) v B hx ex (fun l=>(m l).many)
    rw [show a+4+3=a+7 from rfl] at l
    omega
  intro x hx
  obtain ⟨i,y,hy,rfl⟩:=breakdown hx
  exact (P.down B i).full (b.down P.ok.lip B i) (v.down P.ok.lip i) (m i) (E i) y hy

theorem Board.entire (P:Board A N Z (a+d+2) n z) (b:Bill (a+d+2) n 0 z)
    (B:Prefix 3 (a+d+8) (d+3) z) (v:Tint 3 (a+d+8) (d+3) z f)
    (m:narrowTree (a+4) (d+1) f c) (g:Cover (a+d+1) z) :
    Solid 3 (a+d+8) f c:=by
  induction d generalizing z f with
  | zero=>exact P.third b B v m g
  | succ d ih=>
    intro x hx
    obtain ⟨i,y,hy,rfl⟩:=breakdown hx
    have H:=B.lower (by omega:3≤d.succ+3)
    exact ih (P.down H i) (b.down P.ok.lip H i) (lower_prefix P.ok.lip B i)
      (v.down P.ok.lip i) (m i) (g.move P.ok.lip (B.lower (by omega)) i) y hy

#print axioms Board.entire

end Torus.Pencil.Trio.Deeper
