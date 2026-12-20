import TorusFiveInclination

/-! If every block varies at the second digit, all five profiles
    have multiplicities 2,2,1. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x b : K}

theorem sparse (ht : Valid T) (act : P.allActive) :
    ¬ Density.crowded (fun x b => (fiber (P.F x) b).card) := by
  rintro ⟨x,y,z,c,xy,xz,yz,r,u,v⟩
  obtain ⟨s,t,sn,eq⟩ := P.inclination ht act r xy.symm u
  have q := (P.law_group ht act c s sn t).three x y z xy xz yz
  rw [eq x,eq y,eq z] at q
  dsimp only at r u v
  have := q (by omega) (by omega) (by omega)
  omega

theorem small (ht : Valid T) (act : P.allActive) (x : K) : Small (P.F x) := by
  refine ⟨(P.clean ht x).range,fun c => ?_⟩
  by_contra! h
  exact P.sparse ht act (Density.force (P.clean ht) (P.law ht act)
    (fun u => P.different (act u)) ⟨x,c,h⟩)

theorem fits (ht : Valid T) (act : P.allActive) {f : K → Row}
    (w : ∀ i, Shows (P.F i) (f i)) : Fits f := by
  intro s sn z
  apply minor (P.law ht act s sn z)
  intro i
  exact le_of_eq ((w i).count _).symm

theorem agree (ht : Valid T) (act : P.allActive) {i j : K}
    (e : P.F x j=P.F x i) : P.A x j=P.A x i := by
  by_cases ji : j=i
  · rw [ji]
  choose f w using fun y => encode (P.small ht act y) (P.clean ht y)
  have m : 2 ≤ (fiber (P.F x) (P.F x i)).card :=
    one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩,i,mem_filter.mpr ⟨mem_univ _,rfl⟩,ji⟩
  have de : weight (f x) (P.F x i)=2 := le_antisymm
    (((w x).count _).symm.le.trans ((P.small ht act x).2 _)) (m.trans ((w x).count _).le)
  by_contra! ne
  let s := (P.A x j-P.A x i)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ji)
  obtain ⟨y,yx,pos⟩ := reach (P.fits ht act w) x _ de s sn
  rw [← (w y).count] at pos
  obtain ⟨l,hl⟩ := card_pos.mp pos
  have seen : s ∈ Test.directions P.F x (P.F x i) :=
    Test.member.mpr ⟨sn,y,yx,l,(mem_filter.mp hl).2⟩
  exact (P.restricted ht (act x) _).avoid i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    j (mem_filter.mpr ⟨mem_univ _,e⟩) (Ne.symm ji) s seen
    (div_mul_cancel₀ _ (sub_ne_zero.mpr ji)).symm

#print axioms small
#print axioms agree
end Torus.Five.Profile.Board
