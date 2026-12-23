import TorusFiveShapeEight
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Feasible.low_split (h:Feasible 2 (a+3) (2*(a+3)-1) z) :
    ¬Prefix 2 (a+3) 1 z := by
  cases a with
  | zero => exact h.eight_changes
  | succ a =>
    rw [show a+1+3=a+4 by omega] at h ⊢
    exact h.first_changes

theorem Feasible.low_separates (h:Feasible 2 (a+3) (2*(a+3)-1) z) :
    Active (root 2 z) := by
  by_contra v
  apply h.low_split
  intro x hx y hy
  obtain ⟨i,x,_,rfl⟩:=breakdown hx
  obtain ⟨l,y,_,rfl⟩:=breakdown hy
  have e : root 2 z i=root 2 z l := by by_contra n;exact v ⟨i,l,n⟩
  rw [root,root,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at e
  have q (i:ZMod 2) (x:ℕ) : (2:ℤ) ∣ z (put i x)-z i.val := by
    apply h.lip (i:=1)
    simp [put]
  have u := q i x
  have w := q l y
  norm_num at e ⊢
  omega

theorem Feasible.alternate (h:Feasible 2 (a+3) (2*(a+3)-1) z)
    (li:l≠i) (x y:ℕ) : ¬(2:ℤ)∣z (put l y)-z (put i x) := by
  intro e
  apply h.low_split
  have g (k:ZMod 2) (u v:ℕ) : (2:ℤ)∣z (put k v)-z (put k u) := by
    rw [dy h.lip];exact dvd_mul_right _ _
  have all (r:ℕ) (hr:r<2^(a+3)) : (2:ℤ)∣z r-z (put i x) := by
    obtain ⟨k,s,_,rfl⟩:=breakdown hr
    rcases (by decide : ∀ i l k:ZMod 2,l≠i → k=i ∨ k=l) _ _ k li with rfl|rfl
    · exact g _ _ _
    exact (by have := g k y s;omega)
  intro r hr s hs
  have u:=all r hr
  have v:=all s hs
  norm_num
  omega

theorem Feasible.descend_binary (h:Feasible 2 (a+3) (2*(a+3)-1) z) (i:ZMod 2) :
    Feasible 2 (a+2) (2*(a+2)-1) (nextGraph 2 (a+2) z i) := by
  have q:=no_second h.lip h.free h.low_separates i
  rw [show 2*(a+3)-1=2*(a+2)-1+2 by omega] at h
  exact h.compress i q

theorem Feasible.descend_diff (h:Feasible 2 (a+3) (2*(a+3)-1) z) (i:ZMod 2)
    (hx:x<2^(a+2)) (hy:y<2^(a+2)) :
    z (put i y)-z (put i x)=4*(nextGraph 2 (a+2) z i y-nextGraph 2 (a+2) z i x) := by
  have q:=no_second h.lip h.free h.low_separates i
  rw [dy h.lip,cut_diff (Lip.sub h.lip i) q hx hy,←mul_assoc]
  rfl

#print axioms Feasible.alternate
#print axioms Feasible.descend_binary
#print axioms Feasible.descend_diff
end Torus.Pencil
