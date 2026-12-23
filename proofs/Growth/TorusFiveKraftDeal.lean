import TorusFiveKraftSum
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

abbrev F:=ZMod 3

def player (f:F→F) (i:F) := (#(rays f i 1),#(rays f i 2))

def deal (f:F→F) := ∃i j k:F,i≠j ∧ i≠k ∧ j≠k ∧ player f i=(1,0) ∧
   player f j=(0,1) ∧ player f k=(1,1)

instance (f:F→F):Decidable (deal f):=by unfold deal;infer_instance

set_option synthInstance.maxSize 5000
theorem deal_table : ∀u v w:F, (∃i j:F,Trio.triple u v w i≠Trio.triple u v w j) →
    (∃i j:F,j≠i ∧ Trio.triple u v w j=Trio.triple u v w i) → deal (Trio.triple u v w):=by
  decide +kernel

theorem dealt (h:Feasible 3 (a+1) n z) (act:Active (root 3 z)) : deal (root 3 z):=by
  let f:=root 3 z
  have E:=deal_table (f 0) (f 1) (f 2)
  rw [Trio.recode] at E
  exact E act (h.duplicate (by decide))

theorem total (h:Feasible 3 (a+1) n z) (act:Active (root 3 z)) (g:ℕ→ℕ→ℕ) :
    (∑i:F,g #(rays (root 3 z) i 1) #(rays (root 3 z) i 2)) =
     g 1 0+g 0 1+g 1 1:=by
  obtain ⟨i,j,k,I,J,K,A,B,C⟩:=dealt h act
  simp only [player,Prod.mk.injEq] at A B C
  have V:(univ:Finset F)={i,j,k}:=by
    symm;apply eq_of_subset_of_card_le (subset_univ _)
    simp [F,I,J,K]
  rw [V,sum_insert (by simp [I,J]),sum_pair K,A.1,A.2,B.1,B.2,C.1,C.2,add_assoc]

theorem null_ray {f:ZMod p→ZMod p} (flat:¬Active f) (i r:ZMod p) (e:r≠0):
    #(rays f i r)=0:=by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j J
  have ne: j≠i:=(mem_filter.mp J).2.1
  have H: f j=f i:=Classical.byContradiction (fun g=>flat ⟨j,i,g⟩)
  have := (ray_mem ne).mp J
  simp [slope,H,e.symm] at this

#print axioms total

end Torus.Pencil.Coding
