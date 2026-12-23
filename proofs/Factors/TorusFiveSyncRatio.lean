import TorusFiveSyncSplit
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Tint.binary_quarter (v:Tint 2 (a+4) 1 z f)
    (h:Feasible 2 (a+4) (2*(a+4)-1) z) (m:Moves 2 (a+4) f) :
    ∃ B:ZMod 2, groupSize 2 (a+4) f B=2^(a+2) ∧
      ∃ i j:ZMod 2, ∀ x<2^(a+2), f (put i (put j x))=B := by
  obtain ⟨⟨i,u⟩,⟨l,w⟩⟩ := v.binary_middle h m
  have li : l≠i := by rintro rfl;exact w u
  let A:=f (put l 0)
  have same (x:ℕ) (hx:x<2^(a+3)) : f (put l x)=A :=
    Classical.byContradiction fun ne => w ⟨x,hx,0,by positivity,ne⟩
  have fix := (v.down h.lip i).first (a:=a+1) (fun _ _ _ _ d => (Lip.sub h.lip i) d)
  obtain ⟨j,r,ne⟩ := fix.shift u
  have choose : ∃ j r:ZMod 2,j≠r ∧ f (put i (put j 0))≠A ∧ f (put i (put r 0))=A := by
    have e : j≠r := by rintro rfl; exact ne rfl
    by_cases c:f (put i (put r 0))=A
    · exact ⟨j,r,e,fun h => ne (h.trans c.symm),c⟩
    exact ⟨r,j,e.symm,c,(by decide : ∀ a b c:ZMod 2, a≠b → b≠c → a=c) _ _ _ ne c⟩
  obtain ⟨j,r,jr,u,alt⟩ := choose
  let B:=f (put i (put j 0))
  refine ⟨B,?_,i,j,fix j⟩
  have pair (x y:ZMod 2) (ne:x≠y) : (univ:Finset (ZMod 2))={x,y} := by
    symm
    exact (by decide : ∀ a b:ZMod 2, a≠b → ({a,b}:Finset (ZMod 2))=univ) x y ne
  rw [group_total,pair i l li.symm,sum_pair li.symm,group_total,pair j r jr,sum_pair jr]
  have zero {b:ℕ} (g:ℕ→ZMod 2) (c:∀ x<2^b,g x=A) : groupSize 2 b g B=0 := by
    unfold groupSize
    rw [filter_eq_empty_iff.mpr (fun x hx d => u (d.symm.trans (c x (mem_range.mp hx)))),card_empty]
  rw [zero (f ∘ put l) same,zero (b:=a+2) ((f ∘ put i) ∘ put r) (fun x hx => (fix r x hx).trans alt),add_zero,add_zero]
  unfold groupSize
  have q : ∀ x∈range (2^(a+2)), ((f ∘ put i) ∘ put j) x=B := fun x hx => fix j x (mem_range.mp hx)
  rw [filter_true_of_mem q,card_range]

theorem Feasible.binary_quarter (h:Feasible 2 (a+4) (2*(a+4)-1) z)
    (base:Prefix 2 (a+4) 1 z) (diff:¬Prefix 2 (a+4) 2 z) :
    ∃ i j:ZMod 2, ((range (2^(a+4))).filter (fun x => (4:ℤ) ∣ z x-z (put i (put j 0)))).card=2^(a+2) := by
  obtain ⟨f,v⟩ := base.tint
  obtain ⟨B,g,i,j,e⟩ := v.binary_quarter h (v.moves diff)
  have p := Nat.pow_pos (by decide:0<2) (n:=a+2)
  refine ⟨i,j,?_⟩
  unfold groupSize at g
  rw [←g]
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  rw [←e 0 p]
  exact ((v.diff (put_lt i (put_lt j p)) (mem_range.mp hx)).symm.trans eq_comm)

#print axioms Feasible.binary_quarter
end Torus.Pencil
