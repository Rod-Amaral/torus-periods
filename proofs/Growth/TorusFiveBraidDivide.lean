import TorusFiveBraidChoice

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

variable {m:ℕ} {P Q R:Point}

def low (p:ℕ) (P:Point):ZMod p := P.2
def col (p:ℕ) (P:Point):ZMod p := P.1

theorem lower_vertical (q:low p Q=low p P) (r:low p R=low p P) :
    Line m (p*n) P Q R ↔ Line m n (reduce p P) (reduce p Q) (reduce p R) := by
  have div {Q:Point} (h:low p Q=low p P) :
      Q.2-P.2=(p:ℤ)*((reduce p Q).2-(reduce p P).2) := by
    have low : Q.2%p=P.2%p := (ZMod.intCast_eq_intCast_iff ..).mp h
    unfold reduce
    dsimp only
    linear_combination low - Int.emod_add_mul_ediv Q.2 p + Int.emod_add_mul_ediv P.2 p
  constructor
  · intro h
    apply Digits.Flat.line
    apply Digits.shrink (u:=1) (v:=(p:ℤ)) (A:=P) (B:=Q) (C:=R)
      one_ne_zero (Int.natCast_ne_zero.mpr (Tree.prime p).ne_zero)
    · obtain ⟨r,s,t,u,e,f,g,l⟩:=h
      rw [one_mul,←Nat.cast_mul]
      exact ⟨r*t,r*u,s*t,s*u,e.symm,f.symm,g.symm,l.symm,by ring⟩
    · simp [reduce]
    · exact div q
    · simp [reduce]
    exact div r
  rintro ⟨l,m,t,s,lx,ly,mx,my⟩
  refine ⟨l,m,t,(p:ℤ)*s,lx,?_,mx,?_⟩
  · rw [div q,mul_left_comm l,Nat.cast_mul]
    exact ly.mul_left'
  rw [div r,mul_left_comm m,Nat.cast_mul]
  exact my.mul_left'

theorem shadow (h:Line p (p*n) P Q R) :
    (low p Q=low p P ∧ low p R=low p P) ∨ ∃ g:ZMod p→ZMod p,
      col p P=g (low p P) ∧ col p Q=g (low p Q) ∧ col p R=g (low p R) := by
  obtain ⟨l,m,t,s,lx,ly,mx,my⟩:=h
  have x {Q:Point} {l:ℤ} (e:Q.1-P.1≡l*t [ZMOD p]) :
      col p Q-col p P=(l:ZMod p)*t:=by
    simp only [col,←Int.cast_sub,←Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff ..).mpr e
  have y {Q:Point} {l:ℤ} (e:Q.2-P.2≡l*s [ZMOD (p*n:ℕ)]) :
      low p Q-low p P=(l:ZMod p)*s:=by
    simp only [low,←Int.cast_sub,←Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff ..).mpr
      (e.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)))
  by_cases z:(s:ZMod p)=0
  · left
    exact ⟨sub_eq_zero.mp (by rw [y ly,z,mul_zero]),sub_eq_zero.mp (by rw [y my,z,mul_zero])⟩
  right
  refine ⟨fun v=>col p P+(v-low p P)/s*t,by simp,?_,?_⟩
  · dsimp only
    rw [y ly,mul_div_cancel_right₀ _ z,←x lx]
    ring
  dsimp only
  rw [y my,mul_div_cancel_right₀ _ z,←x mx]
  ring

#print axioms lower_vertical
#print axioms shadow
end Torus.Paired.Braid
