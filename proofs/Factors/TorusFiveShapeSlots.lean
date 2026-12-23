import TorusFiveShapeCells
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

open Finset
variable {g:Fin (2*2^a)→Cell a}

theorem slot_surj (ha:0<a) (cap:Cap (2^a) (2^(2*a-1)) (reprPoint ∘ g)) :
    Function.Surjective (slot ∘ g) := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  have first : Shear.First (reprPoint ∘ g) := by
    rw [Shear.First,show a+1+a=2*(a+1)-1 by omega]
    exact cap
  rintro ⟨e,x⟩
  obtain ⟨j,h,d⟩:=Shear.prescribed first (e.val:ZMod 2) x.val
  refine ⟨j,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · change (g j).2.val%2=e.val
    change (↑((g j).2.val:ℤ):ZMod 2)=e.val at h
    rw [Int.cast_natCast,ZMod.natCast_eq_natCast_iff] at h
    exact Eq.trans h (Nat.mod_eq_of_lt e.isLt)
  have D : (2:ℤ)^(a+1)∣((g j).1.val:ℤ)-x.val:=d
  exact ((mod_nat.mp D).eq_of_lt_of_lt x.isLt (g j).1.isLt).symm

theorem slot_bij (ha:0<a) (cap:Cap (2^a) (2^(2*a-1)) (reprPoint ∘ g)) :
    Function.Bijective (slot ∘ g) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨slot_surj ha cap,by simp [Slot]⟩

theorem assemble_injective (ha:0<a) : Function.Injective (assemble ha) := by
  intro P Q e
  have eq : univ.image (cell ha P)=univ.image (cell ha Q):=congrArg Subtype.val e
  have same (i:Slot a) : cell ha P i=cell ha Q i := by
    have mem : cell ha P i∈univ.image (cell ha Q) := eq ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩:=mem_image.mp mem
    have v:=(read_cell ha Q j).symm.trans ((congrArg slot hj).trans (read_cell ha P i))
    rw [v] at hj
    exact hj.symm
  funext i
  apply Layer.ext
  intro x
  let j:Slot a := (i,⟨x%2^a,Nat.mod_lt _ (by positivity)⟩)
  have w:=congrArg (fun y => (reprPoint y).2) (same j)
  simp only [cell_repr,raw_y,j,Layer.rep] at w
  omega

structure Frame (a:ℕ) where
  g : Fin (2*2^a)→Cell a
  ok : Cap (2^a) (2^(2*a-1)) (reprPoint ∘ g)
  loc : Slot a ≃ Fin (2*2^a)
  at_loc : ∀ i, slot (g (loc i))=i

variable (B:Frame a)

def Frame.atXY (e:Fin 2) (x:ℕ) := B.loc (e,⟨x%2^a,Nat.mod_lt _ (by positivity)⟩)

theorem Frame.horiz (e:Fin 2) (x:ℕ) : (B.g (B.atXY e x)).1.val=x%2^a :=
  congrArg (fun i:Slot a => i.2.val) (B.at_loc (e,⟨x%2^a,Nat.mod_lt _ (by positivity)⟩))

theorem Frame.vert (e:Fin 2) (x:ℕ) : (B.g (B.atXY e x)).2.val%2=e.val :=
  congrArg (fun i:Slot a => i.1.val) (B.at_loc (e,⟨x%2^a,Nat.mod_lt _ (by positivity)⟩))

def Frame.ordinate (e:Fin 2) (x:ℕ) : ℤ := ((B.g (B.atXY e x)).2.val:ℤ)/2

theorem Frame.rejoin (e:Fin 2) (x:ℕ) :
    ((B.g (B.atXY e x)).2.val:ℤ)=e.val+2*B.ordinate e x := by
  have := B.vert e x
  unfold ordinate
  omega

#print axioms slot_bij
#print axioms assemble_injective
#print axioms Frame.rejoin
end Torus.Dyadic
