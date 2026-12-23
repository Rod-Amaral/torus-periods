import TorusFiveThirdPrice
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}
structure Board (A N:ℕ) (Z:ℕ→ℤ) (a n:ℕ) (z:ℕ→ℤ) : Prop where
  top:Feasible 3 A N Z
  bound:N≤2*A+1
  sub:Below 3 A N Z (a+6) (n+4+5+(a+2)) z
  live:¬Quiet 3 (a+6) z
  pre:Prefix 3 (a+6) 2 z
  price:Leftover (a+2) (n+4) z

variable (P:Board A N Z a n z)
include P

theorem Board.ok : Feasible 3 (a+6) (n+4+5+(a+2)) z := P.sub.valid P.top

theorem Board.win (i:T) : Window A N Z a n (child z i) :=
  ⟨P.top,P.bound,P.sub.branch i,P.sub.no_exit (by decide) P.top P.bound P.live P.pre.flat i,
   (lower_prefix P.ok.lip P.pre i).flat,P.price.move P.ok.lip P.pre i⟩

theorem Board.follows (v:Tint 3 (a+6) 2 z f) {y:ℕ} (hx:x<3^(a+3)) (hy:y<3^(a+3)) :
    f (put i (tip j k x))=f (put i (tip j t y)) ↔ color (child z i) j k=color (child z i) j t := by
  have H:Lip 3 z:=P.ok.lip
  have D:=((v.down H i).down (Lip.sub H i) j).diff (put_lt k hx) (put_lt t hy)
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub (Lip.sub H i) j),
    residue (Lip.sub (Lip.sub H i) j)] at D
  exact D


theorem Board.vote (v:Tint 3 (a+6) 2 z f) : ∃c:T,∀i:T,offOne (a+3) (f ∘ put i) c:=by
  obtain ⟨c,m⟩:=shade (a:=a+1) (d:=1) P.top P.bound P.sub (by omega) P.live P.pre v P.price
  exact ⟨c,m⟩

theorem Board.find (v:Tint 3 (a+6) 2 z f)
    (m:offOne (a+3) (f ∘ put i) c)
    (e:¬Solid 3 (a+5) (f ∘ put i) c) :
    ∃j k t u:T,Duo A N Z a n (child z i) j k t ∧
      (∀x<3^(a+3), f (put i (tip j k x))=c) ∧
      ∃s:T,s≠c ∧ ∀x<3^(a+3), f (put i (tip j u x))=s:=by
  obtain ⟨j,u,g⟩:=m
  have E:∃ x<3^(a+3), f (put i (tip j u x))≠c:=by
    by_contra! R
    apply e
    intro x hx
    obtain ⟨s,y,hy,rfl⟩:=breakdown hx
    obtain ⟨r,w,hw,rfl⟩:=breakdown hy
    by_cases h:(s,r)=(j,u)
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
      exact R _ hw
    exact g s r h w hw
  obtain ⟨x,hx,ne⟩:=E
  have same (r:T) (ru:r≠u) (y:ℕ) (hy:y<3^(a+3)): f (put i (tip j r y))=c :=
    g j r (by simp [ru]) y hy
  let k:=u+1
  let t:=u-1
  have ku:k≠u:=by simp [k]
  have tu:t≠u:=by simp [t]
  have tk:t≠k:=(by decide:∀u:T,u-1≠u+1) u
  have act:Active (root 3 (child (child z i) j)):=by
    refine ⟨u,k,fun h=>ne (((P.follows v hx hx).mpr h).trans (same k ku _ hx))⟩
  have d:Duo A N Z a n (child z i) j k t:=⟨P.win i,act,tk,
    (P.follows v hx hx).mp ((same t tu _ hx).trans (same k ku _ hx).symm)⟩

  exact ⟨j,k,t,u,d,same k ku,_,ne,fun y hy=>(P.follows v hy hx).mpr rfl⟩

theorem Board.fixed (v:Tint 3 (a+6) 2 z f) (s:Solid 3 (a+5) (f ∘ put i) c) :
    Prefix 3 (a+5) 2 (child z i):=by
  intro x hx y hy
  exact ((v.down P.ok.lip i).diff hx hy).mp ((s _ hx).trans (s _ hy).symm)

#print axioms Board.find

end Torus.Pencil.Trio.Deeper
