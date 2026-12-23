import TorusFiveThirdLink
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable (P:Board A N Z (a+1) n z)
    (h:Duo A N Z (a+1) n (child z i) j k t)
    (ext:∀l:T,l≠i→Prefix 3 (a+6) 3 (child z l))
include P h ext

theorem Board.core (p:Bill (a+1) n 0 z) :
    Core A N Z (a+1) n (kernelRow (a+1) z i j k):=by
  refine ⟨P.top,P.bound,?_,h.live,h.pre,?_⟩
  · rw [show n+7+(a+1)=n+6+(a+1+1) by omega]
    exact h.sub
  intro x hx d hd le s ns
  have H:=h.win.valid
  obtain ⟨r,R⟩:=(H.restrict j).slot h.active h.ne h.same
  have G:=(R x hx).branch H
  have X:=put_lt j (put_lt k hx)
  have w:load (a+7) 0 r z (put i (put j (put k x)))=0:=by
    rw [in_prefix P.ok.lip (P.pre.lower (by decide:0+1≤2)) i X G.1,G.2.1,mul_zero]
  have v:=p (put i (tip j k x)) (put_lt i X) r G.1 w d hd le s ns 1 (by decide)
  rw [P.cash h ext (d:=0) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=0) hx (by decide) (by decide:(2:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(2:T)≠0)] at v
  have D:=(Nat.mul_le_mul_left 3 (gap_shift (Lip.sub (H.restrict j).lip k) h.ready hx d s)).trans
    (gap_branch (H.restrict j).lip k (a+4) (d+1) x s)
  have C:=(Nat.mul_le_mul_left 3 D).trans (gap_branch H.lip j (a+5) (d+1) (put k x) s)
  have F:=(Nat.mul_le_mul_left 3 C).trans (gap_branch P.ok.lip i (a+6) (d+1) (put j (put k x)) s)
  change 3*(3*(3*gap (a+4) d s (kernelRow (a+1) z i j k) x)) ≤
    gap (a+7) (d+1) s z (put i (put j (put k x))) at F

  rw [show a+1+5=a+6 from rfl,show a+1+6=a+7 from rfl,
     pow_succ' 3 (a+5),pow_succ' 3 (a+4),pow_succ' 3 (a+3)] at v
  unfold tip at v
  rw [show a+1+2=a+3 from rfl,show a+1+3=a+4 from rfl,early]
  omega

theorem Board.impossible (p:Bill (a+1) n 0 z) (g:Feasible 3 (a+7) (2*(a+7)+1) z) :
    False:=by
  apply (P.core h ext p).impossible
  intro x hx
  have H:=h.win.valid
  obtain ⟨r,R⟩:=(H.restrict j).slot h.active h.ne h.same
  have G:=(R x hx).branch H
  have X:=put_lt j (put_lt k hx)
  have w:load (a+7) 0 r z (put i (tip j k x))=0:=by
    unfold tip
    rw [in_prefix P.ok.lip (P.pre.lower (by decide:0+1≤2)) i X G.1,G.2.1,mul_zero]
  have v:=seven (a:=a+3) (x:=put i (tip j k x)) (d:=2) (s:=1) (t:=2) g (put_lt i X)
    G.1 w le_rfl (by omega) (.inr (by decide)) (by decide) (fun _=>by decide)
  dsimp only [freePart] at v
  rw [show a+3+4=a+7 from rfl,show a+3+3=a+6 from rfl,
    P.cash h ext (d:=0) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=0) hx (by decide) (by decide:(2:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=1) hx (by decide) (by decide:(2:T)≠0),
    P.cash h ext (d:=2) hx (by decide) (by decide:(1:T)≠0),
    P.cash h ext (d:=2) hx (by decide) (by decide:(2:T)≠0),
    pow_succ' 3 (a+5),pow_succ' 3 (a+4),pow_succ' 3 (a+3)] at v
  rw [show a+1+2=a+3 from rfl,show a+1+3=a+4 from rfl,early]
  omega

#print axioms Board.impossible

end Torus.Pencil.Trio.Deeper
