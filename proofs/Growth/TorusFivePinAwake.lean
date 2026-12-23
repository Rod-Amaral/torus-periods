import TorusFivePinEdge
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {A N:ℕ} {Z:ℕ→ℤ}
variable (P:Window A N Z a n z)
include P

theorem Window.clear
    (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) (nr:r≠0) :
    cross 1 1 r z i j.val=0 := by
  have h:=P.valid
  obtain ⟨l,s,li,si,sl⟩:∃l s:T,l≠i ∧ s≠i ∧ s≠l:=
    ⟨i+1,i-1,by simp,by simp,(by decide:∀i:T,i-1≠i+1) i⟩
  have g (k m:T) (ki:k≠i) (mi:m≠i) (mk:m≠k) :
      freq z k (color z i j+r*(k-i))=0 := by
    have v:¬Active (root 3 (child z k)):=fun w=>ki (P.block.lone y w)
    have E:=common_value (a:=a+3) h (P.block.live k) P.flat
      v ki.symm mk mi tj same
    apply sum_eq_zero
    intro x _
    rw [←E x]
    have b:=mul_ne_zero nr (sub_ne_zero.mpr ki)
    simp [b]
  rw [hits h.lip P.flat li si sl,g l s li si sl,g s l si li sl.symm,add_zero]


theorem Window.awake (y:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) :
    ¬Quiet 3 (a+3) (Torus.Tree.cut 3 (a+3) (child (child z i) j)) := by
  intro q'
  have sub:=P.valid.restrict i
  have q:=no_second sub.lip sub.free y j
  obtain ⟨x,hx,L⟩:=P.block.need y tj same q'
  have g (r:T) (nr:r≠0) : load (a+5) 1 r z (put i (put j x))=
      3*cross (a+3) 1 r (child z i) j x:=by
    rw [load_step P.valid.lip,scale_cross P.valid.lip P.flat,P.clear y tj same nr,
      load_step sub.lip,shift_load (Lip.sub sub.lip j) q 0 r hx,q' x hx r (mem_units.mpr nr)]
    simp
  have b:=only_sum sub.lip y tj same x (a+3)
  rw [show a+1+4=a+5 from rfl,show a+1+2=a+3 from rfl,g 1 (by decide),g 2 (by decide)] at L
  have pos:=Nat.pow_pos (prime 3).pos (n:=a+3)
  omega

#print axioms Window.awake

end Torus.Pencil.Trio.Deeper
