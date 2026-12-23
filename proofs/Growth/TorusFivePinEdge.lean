import TorusFivePinDown
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ}

structure Window (A N:ℕ) (Z:ℕ→ℤ) (a n:ℕ) (z:ℕ→ℤ) : Prop where
  top:Feasible 3 A N Z
  bound:N≤2*A+1
  sub:Below 3 A N Z (a+5) (n+4+5+(a+1)) z
  live:¬Quiet 3 (a+5) z
  flat:¬Active (root 3 z)
  price:Leftover (a+1) (n+4) z

variable (P:Window A N Z a n z)
include P

theorem Window.block : Block (a+1) (n+4) z :=
  ⟨P.sub.valid P.top,by omega,P.flat,P.sub.no_exit (by decide) P.top P.bound P.live P.flat,P.price⟩

theorem Window.valid : Feasible 3 (a+5) (n+7+a+3) z := by
  rw [show n+7+a+3=n+4+5+(a+1) by omega]
  exact P.block.ok
theorem Window.neighbor
    (y:Active (root 3 (child z l))) (il:i≠l) :
    ∃r:T,Margin (a+2) (n+7+a) (child z i) r := by
  have h:=P.valid
  have v:¬Active (root 3 (child z i)):=fun w=>il (P.block.lone y w)
  obtain ⟨s,si,sl⟩:=other il.symm
  have u:¬Active (root 3 (child z s)):=fun w=>sl (P.block.lone y w)
  obtain ⟨t,j,jt,e⟩:=(h.restrict i).duplicate (by decide)
  obtain ⟨r,nr,g⟩:=unique_hit (a:=a+3) h (P.block.live s) P.flat
    u si.symm sl.symm il.symm y jt e
  have hit (k:T):cross 1 1 r z i k.val=1:=by
    obtain ⟨H⟩:=tiles_exist h
    have same:color z i k=color z i t:=Classical.byContradiction fun p=>v ⟨k,t,p⟩
    rw [H.cross h.lip P.flat,same,←H.cross h.lip P.flat,g]
  refine ⟨r,⟨h.restrict i,v,(P.sub.branch i).no_exit (by decide) P.top P.bound (P.block.live i) v,nr,?_⟩⟩
  intro x hx
  obtain ⟨k,p,hp,rfl⟩:=breakdown hx
  have V:=load_any (d:=1) h.free (put_lt i hx) nr
  rw [load_step h.lip,scale_cross h.lip P.flat,hit k,one_mul,pow_succ' 3 (a+3),
    pow_succ' 3 (a+2)] at V
  rw [show a+2+2=a+4 by omega]
  omega

theorem Window.edge
    (y:Active (root 3 (child z l))) (il:i≠l) (j:T) :
    cross 1 1 1 z i j.val + cross 1 1 2 z i j.val ≤ 1 := by
  have h:=P.valid
  obtain ⟨H⟩:=tiles_exist h
  obtain ⟨s,si,sl⟩:=other il.symm
  have v:¬Active (root 3 (child z i)):=fun w=>il (P.block.lone y w)
  have f:¬Active (root 3 (child z s)):=fun w=>sl (P.block.lone y w)
  have A:H.m l=color z i j:=common_value (a:=a+3) h (P.block.live i) P.flat v il.symm si sl (H.diff l) (H.same l) j
  have B:H.m s=color z i j:=common_value (a:=a+3) h (P.block.live i) P.flat v si il.symm sl.symm (H.diff s) (H.same s) j
  have C:H.r s=H.m s:=Classical.byContradiction fun g=>f ⟨_,_,g⟩
  rw [hits h.lip P.flat il.symm si sl,hits h.lip P.flat il.symm si sl,
    H.count,H.count,H.count,H.count,C,A,B]
  exact (by decide:∀c x u v:T,v≠0→u≠0→
    rwgt c x (c+1*v)+rwgt c c (c+1*u)+(rwgt c x (c+2*v)+rwgt c c (c+2*u))≤1)
      _ _ _ _ (sub_ne_zero.mpr il.symm) (sub_ne_zero.mpr si)

theorem Window.saved
    (y:Active (root 3 (child z l))) (il:i≠l) : Save (a+2) (n+4) (child z i) := by
  have h:=P.valid
  intro x hx
  obtain ⟨j,w,_,rfl⟩:=breakdown hx
  have B:=P.price _ (put_lt i hx)
  have f:=delayed_branch h.lip i (a+4) (n+4) (put j w)
  have g:=Nat.mul_le_mul_right (3^(a+3)) (P.edge y il j)
  rw [add_mul,one_mul] at g
  rw [show a+1+4=a+5 from rfl,early,low_clear h.lip P.flat (by decide:(1:T)≠0),low_clear h.lip P.flat (by decide:(2:T)≠0),
    load_step h.lip (d:=1),load_step h.lip (d:=1),scale_cross h.lip P.flat,scale_cross h.lip P.flat,
    pow_succ' 3 (a+3)] at B
  rw [show a+4+1=a+5 from rfl] at f
  rw [show a+2+2=a+4 from rfl,early]
  rw [pow_succ' 3 (a+2)] at B g
  omega


theorem Window.ordinary (y:Active (root 3 (child z l))) (il:i≠l) :
    Prefix 3 (a+4) (a+2) (child z i) := by
  obtain ⟨r,H⟩:=P.neighbor y il
  have B:=P.saved y il
  have D:Below 3 A N Z (a+4) (n+6+a+3) (child z i):=by
    rw [show n+6+a+3=n+4+5+a by omega]
    exact P.sub.branch i
  rw [show n+7+a=n+6+a+1 by omega] at H
  exact cascade (a:=a) (n:=n+6+a) P.top P.bound D H B (by omega) (by omega)
#print axioms Window.ordinary

end Torus.Pencil.Trio.Deeper
