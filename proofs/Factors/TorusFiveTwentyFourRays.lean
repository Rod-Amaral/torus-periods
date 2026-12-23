import TorusFiveTwentyFourActive
namespace Torus.TwentyFour
open Finset
variable {B : Board} {r : K} {s : Par}

def Board.ray (T : Board) (t : H) (i : I) := T.X i-t*T.Y i
abbrev Graph.ray (A : Graph B r s) (t x : H) := x-t*A.Y x

theorem Board.ray_line {i j k : I} (t : H) (pi : B.par i=s) (pj : B.par j=s) (pk : B.par k=s)
    (hj : B.ray t j=B.ray t i) (hk : B.ray t k=B.ray t i) :
    Line 8 32 (B.f i) (B.f j) (B.f k) := by
  let S := univ.filter (fun v => B.par v = s)
  have mem {v} (h : B.par v=s) : v ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  have sm : ∀ a ∈ S, ∀ b ∈ S, (B.f a).2 ≡ (B.f b).2 [ZMOD (2:ℕ)] :=
    fun _ e _ f => (ZMod.intCast_eq_intCast_iff _ _ 2).mp
      ((mem_filter.mp e).2.trans (mem_filter.mp f).2.symm)
  exact Tall.tilt (n:=8) B.f S 2 sm t (B.ray t i)
    i (Tall.mem_part.mpr ⟨mem pi,rfl⟩) j (Tall.mem_part.mpr ⟨mem pj,hj⟩)
    k (Tall.mem_part.mpr ⟨mem pk,hk⟩)

theorem Graph.board_ray (A : Graph B r s) (t x : H) :
    B.ray t (A.idx x) = A.ray t x := by rw [Board.ray,A.hor]

theorem Graph.only_two (A : Graph B r s) {t x y u : H} (xy : x ≠ y) (xu : x ≠ u)
    (hy : A.ray t y=A.ray t x) (hu : A.ray t u=A.ray t x) : y=u := by
  by_contra ne
  exact B.avoid (A.inj.ne xy) (A.inj.ne xu) (A.inj.ne ne)
    (Board.ray_line t (A.par x) (A.par y) (A.par u) (by rwa [A.board_ray,A.board_ray])
      (by rwa [A.board_ray,A.board_ray]))
    (B.vertical3 ((A.row y).trans (A.row x).symm) ((A.row u).trans (A.row x).symm))

theorem Graph.line_tag (A : Graph B r s) {t : H} (ht : low t=1) (x : H) :
    low (A.ray t x)=A.tag := by
  rw [Graph.ray,map_sub,map_mul,ht,one_mul,A.parity]
  exact (by decide : ∀ a b : Par, a-(a+b)=b) _ _

theorem Graph.join (A : Graph B r s) {x y : H} (h : low x ≠ low y) :
    ∃ t : H, low t=1 ∧ A.ray t y = A.ray t x := by
  have ne : low (A.Y x) ≠ low (A.Y y) := by rw [A.parity,A.parity];exact fun e => h (add_right_cancel e)
  have odd (a b : H) (e : low a ≠ low b) : low (b-a)=1 := by
    rw [map_sub]
    exact (by decide : ∀ x y : Par, x ≠ y → y-x=1) _ _ e
  have u := odd _ _ ne
  have inv := (by decide : ∀ x : H, low x=1 → x*x=1) _ u
  refine ⟨(y-x)*(A.Y y-A.Y x),by rw [map_mul,u,odd x y h,one_mul],?_⟩
  unfold Graph.ray
  linear_combination -(y-x)*inv

abbrev side (a : Par) := {u : H // low u = a}

theorem side_card (a : Par) : Fintype.card (side a)=4 := by
  rcases (by decide : ∀ a : Par, a=0 ∨ a=1) a with rfl|rfl <;> decide

theorem Graph.opposite (A : Graph B r s) {t : H} (ht : low t=1) (x : H) :
    ∃ y : H, low x ≠ low y ∧ A.ray t y=A.ray t x := by
  let d := low x + 1
  have ne (y : side d) : low x ≠ low y.val := by
    rw [y.property]
    exact (by decide : ∀ v : Par, v ≠ v+1) _
  choose f hf hz using fun y : side d => A.join (ne y)
  let g (y : side d) : side 1 := ⟨f y,hf y⟩
  have inj : Function.Injective g := by
    intro y z e
    have eq : f y=f z := congrArg Subtype.val e
    have v := hz y
    rw [eq] at v
    exact Subtype.ext (A.only_two (fun h => ne y (congrArg low h))
      (fun h => ne z (congrArg low h)) v (hz z))
  have onto := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [side_card,side_card]⟩).2
  obtain ⟨y,e⟩ := onto ⟨t,ht⟩
  have et : f y=t := congrArg Subtype.val e
  exact ⟨_,ne y,by rw [← et];exact hz y⟩

theorem Graph.unique (A : Graph B r s) {t x y : H} (ht : low t=1)
    (h : low x=low y) (e : A.ray t y=A.ray t x) : x=y := by
  obtain ⟨u,ne,hz⟩ := A.opposite ht x
  by_contra bad
  exact ne (h.trans (congrArg low (A.only_two bad (fun z => ne (congrArg low z)) e hz)))

theorem Graph.meets (A : Graph B r s) {t b : H} (ht : low t=1) (hb : low b=A.tag) :
    ∃ x y : H, x ≠ y ∧ A.ray t x=b ∧ A.ray t y=b := by
  let f (x : side 0) : side A.tag := ⟨A.ray t x,A.line_tag ht _⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (A.unique ht (x.property.trans y.property.symm) (congrArg Subtype.val he.symm))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [side_card,side_card]⟩).2
  obtain ⟨x,e⟩ := onto ⟨b,hb⟩
  have eq : A.ray t x=b := congrArg Subtype.val e
  obtain ⟨y,ne,ey⟩ := A.opposite ht x
  exact ⟨x,y,fun e => ne (congrArg low e),eq,ey.trans eq⟩

#print axioms Graph.unique
#print axioms Graph.meets
end Torus.TwentyFour
