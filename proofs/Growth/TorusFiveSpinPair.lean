import TorusFiveSpinFlip
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

variable {D:Curve p}

theorem freeze_pair (nz:delta D z≠0) (ne:z≠y) (u:x≠z) (v:x≠y) :
    flip D (flip D z y) (flip D z x) = lin (-jac D y z) (offset D y z) (rev y x) := by
  have t:flip D z x-flip D z y=delta D z*(x-y)/((x-z)*(z-y)) := by
    have :=sub_ne_zero.mpr u
    have :=sub_ne_zero.mpr ne
    have :=sub_ne_zero.mpr ne.symm
    unfold flip;field_simp;ring
  have hz:=sub_ne_zero.mpr ne
  have hw:=sub_ne_zero.mpr ne.symm
  have hx:=sub_ne_zero.mpr u
  have ht:=sub_ne_zero.mpr v
  have g : delta D (flip D z y)=delta D z*jac D y z/(z-y)^2 :=
    (eq_div_iff (pow_ne_zero _ hz)).mpr (delta_flip D ne)
  rw [flip,g,t]
  unfold flip lin offset rev
  field_simp
  ring

theorem pair_lin (nz:delta D z≠0) (ne:z≠y) (first:loss S (flip D z)≤e)
    (second:loss S (flip D (flip D z y))≤e) :
    loss S (lin (-jac D y z) (offset D y z) ∘ rev y) ≤ 2*e+2 := by
  let g:=flip D (flip D z y) ∘ flip D z
  have c:loss S g ≤ 2*e:=(triangle S (flip_inj nz) (f:=flip D (flip D z y)) (h:=g)
    (fun _=>rfl)).trans (by omega)
  have incl:miss S (lin (-jac D y z) (offset D y z) ∘ rev y) ⊆ miss S g ∪ {z,y}:=by
    intro x h
    obtain ⟨hx,out⟩:=mem_miss.mp h
    by_cases w:x∈({z,y}:Finset F)
    · exact mem_union_right _ w
    simp only [mem_insert,mem_singleton,not_or] at w
    exact mem_union_left _ (mem_miss.mpr ⟨hx,by
      unfold g;rw [Function.comp_apply,freeze_pair nz ne w.1 w.2];exact out⟩)
  exact ((card_le_card incl).trans (card_union_le _ _)).trans (Nat.add_le_add c card_le_two)

#print axioms pair_lin
end
end Torus.Mirror.Spin
