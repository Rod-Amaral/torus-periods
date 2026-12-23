import TorusFiveNextTwin
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem twin_clear (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (nr:r≠0) :
    cross 1 1 r z i j.val=0 := by
  obtain ⟨l,s,li,si,sl⟩:∃l s:T,l≠i ∧ s≠i ∧ s≠l:=
    ⟨i+1,i-1,by simp,by simp,(by decide:∀i:T,i-1≠i+1) i⟩
  have g (k m:T) (ki:k≠i) (mi:m≠i) (mk:m≠k) :
      freq z k (color z i j+r*(k-i))=0 := by
    have v:¬Active (root 3 (child z k)):=fun w=>ki (wide_lone h flat y w)
    have E:=common_value (a:=a+2) h (by omega) (odd_index (by omega) (by decide)) flat
      v ki.symm mk mi tj same
    apply sum_eq_zero
    intro x _
    rw [←E x]
    have b:=mul_ne_zero nr (sub_ne_zero.mpr ki)
    simp [b]
  rw [hits h.lip flat li si sl,g l s li si sl,g s l si li sl.symm,add_zero]

#print axioms twin_clear

end Torus.Pencil.Trio
