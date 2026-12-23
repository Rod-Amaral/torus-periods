import TorusFiveDuplexGrid
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable (G:Grid n z)
include G

theorem Grid.single_max (H:Label (child z i)) (u:unified (frequent H) (single H) c t)
    (nr:r≠0) (v:0<levels (countC z) i c r) (l w:T) (p:0<countC z l w) :
    levels (countC z) l w r≤levels (countC z) i c r :=by
  obtain ⟨j,f⟩:=u.empty H (G.both.down G.ok.lip i) (G.ok.restrict i) (G.first i) nr (by
    intro j
    have e:color (child z i) j (H.A j)=c:=(u j).1
    have:=G.low e nr
    omega)
  refine G.leader (j:=j) (k:=H.A j) (u j).1 nr f ?_ l w p
  have E:=row_upper H (G.ok.restrict i) (G.first i) (G.act i) (j:=H.A j) (i:=j) rfl
    ⟨by rw [(u j).2.2.1];decide,by rw [(u j).2.2.2];decide⟩
  rw [(u j).2.2.1,(u j).2.2.2] at E
  have hx:=put_lt j (val_lt (H.A j))
  have g:=G.price _ (put_lt i hx) 2 le_rfl (by omega) r (.inr nr) r nr
  rw [show 0+3=3 by decide,steps G.ok.lip G.pre i hx] at g
  norm_num at g
  omega

theorem Grid.double_max (H:Label (child z i)) (u:divided (frequent H) (single H) c)
    (nr:r≠0) (v:3<levels (countC z) i c 1 ∧ 3<levels (countC z) i c 2)
    (l w:T) (p:0<countC z l w) :
    levels (countC z) l w r≤levels (countC z) i c r :=by
  obtain ⟨j,k,e,E,f,d,hd,le,s,ns,g⟩:=late_cost H (G.ok.restrict i) (G.first i) (G.act i)
    (G.both.down G.ok.lip i) u (by
      intro j k e s ns
      have:=G.low e ns
      rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s ns with rfl|rfl <;>omega)
  refine G.leader e nr (f r nr) ?_ l w p
  have hx:=put_lt j (val_lt k)
  have m:=G.price _ (put_lt i hx) d (by omega) le s ns r nr
  have D:=gap_branch G.ok.lip i 2 d (put j k.val) s
  rw [show 0+3=3 by decide,steps G.ok.lip G.pre i hx,ite_eq_right (by omega:d≠2)] at m
  norm_num at m D
  omega

theorem Grid.exclusion (H:Label (child z i)) {p:Bool}
    (b:p=true → unified (frequent H) (single H) c t)
    (w:p=false → divided (frequent H) (single H) c) : ¬contest (countC z) i c p :=by
  rintro ⟨r,nr,v,l,u,y,q⟩
  apply q.not_ge
  cases p with
  | false=>exact G.double_max H (w rfl) nr v l u y
  | true=>exact G.single_max H (b rfl) nr v l u y

#print axioms Grid.exclusion

end Torus.Pencil.Trio.Deeper
