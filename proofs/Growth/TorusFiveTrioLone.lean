import TorusFiveTrioFixed
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem unique_hit (h:Feasible 3 (a+2) (2*(a+2)+1) z) (ha:0<a)
    (floor:2*(a+1)+1≤heightIndex 3 (a+1)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (li:l≠i) (si:s≠i) (sl:s≠l)
    (act:Active (root 3 (child z s))) (ut:u≠t) (e:color z l u=color z l t) :
    ∃r:T,r≠0 ∧ cross 1 1 r z l t.val=1 := by
  obtain ⟨j,k,kj,m⟩:=(h.restrict s).duplicate (by decide)
  have f:=common_value h ha floor flat v li si sl ut e
  have g:=common_value h ha floor flat v si li sl.symm kj m
  have non:∃w:T,color z s w≠color z s j:=by
    obtain ⟨b,c,hb⟩:=act
    by_cases v:color z s b=color z s j
    · exact ⟨c,fun a=>hb (v.trans a.symm)⟩
    exact ⟨b,v⟩
  obtain ⟨w,nw⟩:=non
  have diff:color z s w≠color z l t:=by rw [f 0,←g 0];exact nw
  let r:=(color z s w-color z l t)/(s-l)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr diff) (sub_ne_zero.mpr sl)
  have same:color z l t+r*(s-l)=color z s w:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr sl)]
    ring
  refine ⟨r,nr,?_⟩
  have zero:freq z i (color z l t+r*(i-l))=0:=by
    apply sum_eq_zero
    intro x _
    rw [←f x]
    have b:=mul_ne_zero nr (sub_ne_zero.mpr li.symm)
    simp [b]
  rw [hits h.lip flat sl li.symm si.symm t r,same,at_one j k w kj m nw,zero,add_zero]

theorem lone (h:Feasible 3 4 9 z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  by_contra sl
  obtain ⟨i,u⟩:=not_forall.mp (no_flat_uniform h flat)
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨r,nr,w⟩:=unique_hit (a:=2) h (by decide) (by rw [three_cost]) flat
    u li si sl g jt e
  exact no_one h flat y jt e nr w

#print axioms lone

end Torus.Pencil.Trio
