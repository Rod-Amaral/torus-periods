import TorusFiveArborLevelAllTight
import TorusFiveArborIntact
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- At one input, the first c levels are unused. There are also an
    unfillable direction and a strict loss in two later directions. -/
def Dry (p a b c:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∃ x<p^(a+1), (∀d<c,∀r:ZMod p,r≠0 → load (a+1) d r z x=0) ∧
    ∃ e≤b, c≤e ∧ ∃s, Shield p a e z x s ∧
    ∃ d≤b, c≤d ∧ ∃r, (d,r)≠(e,s) ∧ Loss p a d z x r

theorem Dry.keep (H:Feasible p (a+2) n z) (P:Prefix p (a+2) c z)
    (w:Dry p a b c (child z i)):Dry p (a+1) b c z:=by
  obtain ⟨x,hx,L,e,he,E,s,S,d,hd,D,r,N,R⟩:=w
  refine ⟨put i x,put_lt i hx,?_,e,he,E,s,S.branch H,d,hd,D,r,N,R.branch H.lip⟩
  intro t ht u U
  rw [load_step H.lip,noDebit (P.lower (Nat.succ_le_of_lt ht)) hx U,L t ht u U]
  simp

theorem allDry (odd:2<p) (H:Feasible p (a+2) (a+2+(b+1)) z)
    (low:∀x<p^(a+2),∀d<c,∀r:ZMod p,r≠0 → load (a+2) d r z x=0):Dry p (a+1) b c z:=by
  obtain ⟨x,hx,S,card,f,d,hd,r,ne,w⟩:=H.narrow odd
  obtain ⟨⟨e,s⟩,he⟩:=card_eq_one.mp card
  subst S
  obtain ⟨B,T⟩:=f (e,s) (mem_singleton_self _)
  have past {u:ℕ} {v:F} (R:Loss p (a+1) u z x v):c≤u:=by
    obtain ⟨nr,y,hy,_,g⟩:=R
    by_contra! h
    rw [low y hy u h v nr] at g
    omega
  exact ⟨x,hx,low x hx,e,B,past T.loss,s,T,d,hd,past w,r,fun E=>ne (mem_singleton.mpr E),w⟩

#print axioms Dry.keep
#print axioms allDry

end Depth

end Torus.Pencil.Arbor
