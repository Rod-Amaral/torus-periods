import TorusFiveNextEdge
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem neighbor_cap (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (il:i≠l) (j:T) :
    cross 1 1 1 z i j.val + cross 1 1 2 z i j.val ≤ 1 := by
  obtain ⟨H⟩:=tiles_exist h
  obtain ⟨s,si,sl⟩:=other il.symm
  have v:¬Active (root 3 (child z i)):=fun w=>il (wide_lone h flat y w)
  have f:¬Active (root 3 (child z s)):=fun w=>sl (wide_lone h flat y w)
  have A:H.m l=color z i j:=common_value (a:=a+2) h (by omega)
    (odd_index (by omega) (by decide)) flat v il.symm si sl (H.diff l) (H.same l) j
  have B:H.m s=color z i j:=common_value (a:=a+2) h (by omega)
    (odd_index (by omega) (by decide)) flat v si il.symm sl.symm (H.diff s) (H.same s) j
  have C:H.r s=H.m s:=Classical.byContradiction fun g=>f ⟨_,_,g⟩
  rw [hits h.lip flat il.symm si sl,hits h.lip flat il.symm si sl,
    H.count,H.count,H.count,H.count,C,A,B]
  exact (by decide:∀c x u v:T,v≠0→u≠0→
    rwgt c x (c+1*v)+rwgt c c (c+1*u)+(rwgt c x (c+2*v)+rwgt c c (c+2*u))≤1)
      _ _ _ _ (sub_ne_zero.mpr il.symm) (sub_ne_zero.mpr si)

#print axioms neighbor_cap

end Torus.Pencil.Trio
