import TorusFiveShapeExtract
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

open Finset

theorem Frame.reconstruct (B:Frame a) (ha:0<a) (i:Slot a) :
    cell ha (B.layers ha) i=B.g (B.loc i) := by
  obtain ⟨e,x⟩:=i
  have eq : B.atXY e x.val=B.loc (e,x) := by simp [Frame.atXY,Nat.mod_eq_of_lt x.isLt]
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change x.val=(B.g (B.loc (e,x))).1.val
    rw [←eq,B.horiz,Nat.mod_eq_of_lt x.isLt]
  change (raw (B.layers ha) (e,x)).2.toNat=(B.g (B.loc (e,x))).2.val
  rw [raw_y,←eq]
  change ((e.val:ℤ)+2*B.ordinate e x.val).toNat=_
  rw [←B.rejoin,Int.toNat_natCast]

theorem assemble_surjective (ha:0<a) : Function.Surjective (assemble ha) := by
  intro S
  let e:= (equivFinOfCardEq S.property.1).symm
  let g (i:Fin (2*2^a)) : Cell a := (e i).val
  have cap:Cap (2^a) (2^(2*a-1)) (reprPoint ∘ g) := by
    have inj:Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    intro i j k ij ik jk
    exact S.property.2 _ (e i).property _ (e j).property _ (e k).property
      (inj.ne ij) (inj.ne ik) (inj.ne jk)
  let pick:=Equiv.ofBijective _ (slot_bij ha cap)
  let B:Frame a:=⟨g,cap,pick.symm,pick.apply_symm_apply⟩
  refine ⟨B.layers ha,Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    rw [B.reconstruct ha]
    exact (e (B.loc i)).property
  rw [S.property.1,(assemble ha (B.layers ha)).property.1]

noncomputable def assembly (ha:0<a) : Layers a ≃ Full a :=
  Equiv.ofBijective (assemble ha) ⟨assemble_injective ha,assemble_surjective ha⟩

theorem full_count (a:ℕ) :
    Nat.card (Full (a+2))=2^(7*2^(a+1)-6) := by
  rw [←Nat.card_congr (assembly (by omega:0<a+2)),Layers,Nat.card_fun,layer_count,
    Nat.card_eq_fintype_card (α:=Fin 2),Fintype.card_fin,←pow_mul,pow_succ _ a]
  have := Nat.two_pow_pos a
  congr 1
  omega

theorem count8 : Nat.card (Full 3)=4194304 := by rw [full_count 1];decide
theorem count16 : Nat.card (Full 4)=1125899906842624 := by rw [full_count 2];decide

#print axioms assembly
#print axioms full_count
#print axioms count8
#print axioms count16
end Torus.Dyadic
