import TorusFiveEightRectSplit

/-! Move the two selected points to (0,0) and either (1,0) or (2,0). -/
namespace Torus.Rectangle8
open Finset
variable (B : Board)

def moved (i : I) (a t : ℤ) (v : I) : Point :=
  (a*((B.f v).1-(B.f i).1), (B.f v).2-(B.f i).2-2*t*((B.f v).1-(B.f i).1))

theorem move_cap (i : I) (a t : ℤ) (sq : (a:H)*a=1) : Cap 8 16 (moved B i a t) := by
  intro j k l jk jl kl h
  apply B.cap j k l jk jl kl
  obtain ⟨c,d,u,v,x,y,z,w⟩ := h
  have moveX {r : I} {e : ℤ} (hx : (moved B i a t r).1 - (moved B i a t j).1 ≡ e*u [ZMOD (8:ℕ)]) :
      (B.f r).1 - (B.f j).1 ≡ e*(a*u) [ZMOD (8:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff] at hx ⊢
    simp only [moved,Int.cast_sub,Int.cast_mul] at hx ⊢
    linear_combination (a:H) * hx - ((B.f r).1 - (B.f j).1 : H) * sq
  have moveY {r : I} {e : ℤ} (hx : (moved B i a t r).1 - (moved B i a t j).1 ≡ e*u [ZMOD (8:ℕ)])
      (hy : (moved B i a t r).2 - (moved B i a t j).2 ≡ e*v [ZMOD (16:ℕ)]) :
      (B.f r).2 - (B.f j).2 ≡ e*(v+2*t*(a*u)) [ZMOD (16:ℕ)] := by
    have eq : 2*((B.f r).1-(B.f j).1) ≡ 2*(e*(a*u)) [ZMOD (16:ℕ)] :=
      (moveX hx).mul_left' (c:=2)
    have g := hy.add (eq.mul_left t)
    simp only [moved] at g
    convert g using 1 <;> ring
  exact ⟨c,d,a*u,v+2*t*(a*u),moveX x,moveY x y,moveX z,moveY z w⟩

structure Base (B : Board) (i j : I) (m : H) : Prop where
  diff : i ≠ j
  x0 : B.x i=0
  y0 : B.y i=0
  x1 : B.x j=m
  y1 : B.y j=0
  full : (B.out (B.p i)).card=8

theorem normalize (T : Board) : ∃ (C : Board) (i j : I) (m : H), (m=1 ∨ m=2) ∧ Base C i j m := by
  obtain ⟨i,j,ij,p,sz,nonzero,z⟩ := T.pair
  obtain ⟨A,sq,ok⟩ := unit (T.x j-T.x i) (fun e => nonzero (by rw [e,mul_zero])) nonzero
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective A
  obtain ⟨u,hu⟩ := normal (T.d i j) (by rw [Board.d,map_sub,sub_eq_zero];exact p) z
  let C : Board := ⟨moved T i a u.val,move_cap T i a u.val sq⟩
  have same (r : I) : C.p r=T.p r-T.p i := by
    rw [C.par,T.par,T.par]
    simp only [C,moved,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,show (2:P)=0 by decide,
      zero_mul,sub_zero]
  refine ⟨C,i,j,(a:H)*(T.x j-T.x i),ok,ij,?_,?_,?_,?_,?_⟩
  · simp [C,Board.x,moved]
  · simp [C,Board.y,moved]
  · simp only [C,Board.x,moved,Int.cast_mul,Int.cast_sub]
  · have e := (mem_filter.mp hu).2
    change T.y j-T.y i = 2*(u.val:J)*((T.x j-T.x i).val:J) at e
    rw [Board.x,Board.x,← Int.cast_sub (R:=H),mul_right_comm,double_cast,Int.cast_sub,mul_right_comm] at e
    simp only [C,Board.y,moved,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,sub_eq_zero]
    exact e
  have g : C.out (C.p i) = T.out (T.p i) := by
    ext v
    rw [C.inO,T.inO,same,same,Ne,Ne,sub_left_inj]
  rwa [g]

#print axioms normalize
end Torus.Rectangle8
