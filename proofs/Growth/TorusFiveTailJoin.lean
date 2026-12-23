import TorusFiveTailCover
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

def Due (a:ℕ) (z:ℕ→ℤ) (f:ℕ→T) (c:T) :=
  ∀x<3^(a+7),f x=c→∀r:T,r≠0→load (a+7) 0 r z x=0→
    4*3^(a+7) ≤ 3*six (a+7) z x + 2*3^(a+4)

theorem Board.exempt (P:Board A N Z (a+1) n z)
    (h:Duo A N Z (a+1) n (child z i) j k t)
    (ext:∀l:T,l≠i→Prefix 3 (a+6) 3 (child z l))
    (p:Bill (a+1) n 0 z) (g:Due a z f c)
    (same:∀x<3^(a+4),f (put i (tip j k x))=c) : False:=by
  apply (P.core h ext p).round
  intro x hx
  have H:=h.win.valid
  obtain ⟨r,R⟩:=(H.restrict j).slot h.active h.ne h.same
  have G:=(R x hx).branch H
  have X:=put_lt j (put_lt k hx)
  have w:load (a+7) 0 r z (put i (tip j k x))=0:=by
    unfold tip
    rw [in_prefix P.ok.lip (P.pre.lower (by decide:0+1≤2)) i X G.1,G.2.1,mul_zero]
  have v:=g (put i (tip j k x)) (put_lt i X) (same x hx) r G.1 w
  rw [six,
    P.cash h ext (d:=0) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=0) hx (by decide) (by decide:(2:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(2:T)≠0),
    P.cash h ext (d:=2) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=2) hx (by decide) (by decide:(2:T)≠0),
    pow_succ' 3 (a+6),pow_succ' 3 (a+5),pow_succ' 3 (a+4),pow_succ' 3 (a+3)] at v
  rw [show a+1+2=a+3 from rfl,show a+1+3=a+4 from rfl,early]
  omega


theorem Board.full (P:Board A N Z (a+1) n z) (b:Bill (a+1) n 0 z)
    (v:Tint 3 (a+7) 2 z f) (m:narrow (a+4) f c) (g:Due a z f c) :
    Solid 3 (a+7) f c:=by
  obtain ⟨i,u,U⟩:=m
  have w:Solid 3 (a+6) (f ∘ put i) c:=by
    by_contra e
    obtain ⟨j,k,t,_,d,s,_⟩:=P.find v u e
    exact P.exempt d (fun _ li=>P.across b v u U e li) b g s
  intro x hx
  obtain ⟨l,y,hy,rfl⟩:=breakdown hx
  by_cases li:l=i
  · exact li.symm ▸ w y hy
  exact U l li y hy

#print axioms Board.full

end Torus.Pencil.Trio.Deeper
