import TorusFiveCodeCash
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (B:funded z) (h:Feasible 3 3 7 z) (flat:¬Active (root 3 z))
include B h flat

theorem funded.some_flat : ∃i:T,¬Active (root 3 (child z i)) := by
  by_contra! act
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨i,⟨u,v⟩,le⟩:=(H.result h flat).1
  have P (r:T) (nr:r≠0) (pos:0<core (frequent H) (single H) i r) :
      3≤core (frequent H) (single H) i r := by
    have f:cross 1 1 r z i (H.A i).val≠0:=by rw [H.cross h.lip flat];exact pos.ne'
    have g:=B.low_cross h flat (act i) (H.diff i) (H.same i) nr f
    rw [H.cross h.lip flat] at g
    exact g
  have:=P 1 (by decide) u
  have:=P 2 (by decide) v
  omega

theorem funded.lone (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  by_contra sl
  obtain ⟨i,u⟩:=B.some_flat h flat
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨r,nr,w⟩:=unique_hit (a:=1) h (by decide) (odd_index (by decide) (by decide)) flat
    u li si sl g jt e
  have:=B.low_cross h flat y jt e nr (show cross 1 1 r z l t.val≠0 by omega)
  omega

theorem funded.alone (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (nr:r≠0) : cross 1 1 r z i j.val=0 := by
  have M (l s:T) (li:l≠i) (si:s≠i) (sl:s≠l) :
      freq z l (color z i j+r*(l-i))=0:=by
    apply sum_eq_zero
    intro k _
    apply ite_eq_right
    intro f
    have d:¬Active (root 3 (child z l)):=fun u=>li (B.lone h flat act u)
    have g:=common_value (a:=1) h (by decide) (odd_index (by decide) (by decide)) flat
      d li.symm sl si tj same k
    exact mul_ne_zero nr (sub_ne_zero.mpr li) (by rw [←add_right_inj (color z i j),add_zero,←f,g])
  have li:i+1≠i:=by simp
  have si:i-1≠i:=by simp
  have sl:i-1≠i+1:=(by decide:∀i:T,i-1≠i+1) i
  rw [hits h.lip flat li si sl j r,M _ _ li si sl,M _ _ si li sl.symm]

#print axioms funded.alone

end Torus.Pencil.Trio
