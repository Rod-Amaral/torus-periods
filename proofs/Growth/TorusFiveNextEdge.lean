import TorusFiveNextStrip
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem neighbor (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (il:i≠l) :
    ∃r:T,Margin (a+1) (2*a+6) (child z i) r := by
  have v:¬Active (root 3 (child z i)):=fun w=>il (wide_lone h flat y w)
  obtain ⟨s,si,sl⟩:=other il.symm
  have u:¬Active (root 3 (child z s)):=fun w=>sl (wide_lone h flat y w)
  obtain ⟨t,j,jt,e⟩:=(h.restrict i).duplicate (by decide)
  obtain ⟨r,nr,g⟩:=unique_hit (a:=a+2) h (by omega) (odd_index (by omega) (by decide)) flat
    u si.symm sl.symm il.symm y jt e
  have hit (k:T):cross 1 1 r z i k.val=1:=by
    obtain ⟨H⟩:=tiles_exist h
    have same:color z i k=color z i t:=Classical.byContradiction fun p=>v ⟨k,t,p⟩
    rw [H.cross h.lip flat,same,←H.cross h.lip flat,g]
  have sub:=h.restrict i
  have b:¬Quiet 3 (a+4) z:=not_quiet (a:=a+2) (by decide) ⟨h.lip,h.free⟩
  have w:=Below.no_exit (by decide) h le_rfl .start b flat i
  refine ⟨r,⟨?_,v,Below.no_exit (by decide) h le_rfl (Below.start.branch i) w v,nr,?_⟩⟩
  · rw [show 2*a+6+2=2*(a+4) by omega]
    exact sub
  intro x hx
  obtain ⟨k,p,hp,rfl⟩:=breakdown hx
  have V:=load_any (d:=1) h.free (put_lt i hx) nr
  rw [load_step h.lip,scale_cross h.lip flat,hit k,one_mul,pow_succ' 3 (a+2),
    pow_succ' 3 (a+1)] at V
  rw [show a+1+2=a+3 by omega]
  omega

#print axioms neighbor

end Torus.Pencil.Trio
