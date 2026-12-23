import TorusFiveMixPlane
namespace Torus.Duplex
open Digits
variable {p a b m n : ℕ} {A B C : Point}

theorem flat (L:Line m n A B C) : Flat m n A B C := by
  obtain ⟨i,j,x,y,h,k,t,u⟩ := L
  exact ⟨_,_,_,_,h.symm,k.symm,t.symm,u.symm,by ring⟩

theorem force (hp:p.Prime) (ha:a≤b) (L:Flat p (p^b:ℕ) A B C)
    (dx : ¬B.1 ≡ A.1 [ZMOD p]) (dy : B.2 ≡ A.2 [ZMOD (p^a:ℕ)]) :
    C.2 ≡ A.2 [ZMOD (p^a:ℕ)] := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,E⟩ := L
  have co : IsCoprime (p:ℤ) X := by
    rw [(Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd,hx.dvd_iff]
    exact fun h => dx (Int.modEq_iff_dvd.mpr h).symm
  have div : ((p^a:ℕ):ℤ) ∣ ((p^b:ℕ):ℤ) := by
    simp only [Nat.cast_pow]
    exact pow_dvd_pow _ ha
  have yy := (Int.ModEq.of_dvd div hy).dvd_iff.mpr (Int.modEq_iff_dvd.mp dy.symm)
  have cut : IsCoprime ((p^a:ℕ):ℤ) X := by rw [Nat.cast_pow]; exact co.pow_left
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,←(Int.ModEq.of_dvd div hw).dvd_iff]
  apply cut.dvd_of_dvd_mul_left
  rw [E]
  exact dvd_mul_of_dvd_left yy _

def pack (p a:ℕ) (u:Fin p) (e:Fin (p^a)) (h:ℕ) : Point :=
  (u.val, (e.val:ℤ)+(p^a:ℕ)*h)

theorem code (hp:p.Prime) (ha:a≤b) {i j k:Fin p} {e f:Fin (p^a)} {r s t:ℕ}
    (L:Flat p (p^b:ℕ) (pack p a i e r) (pack p a j e s) (pack p a k f t))
    (ne:i≠j) : e=f := by
  have dx : ¬(j.val:ℤ) ≡ i.val [ZMOD p] := by
    intro w
    have d : j.val ≡ i.val [MOD p] := by exact_mod_cast w
    exact ne (Fin.ext (d.eq_of_lt_of_lt j.isLt i.isLt).symm)
  have work (c:Fin p) (v:Fin (p^a)) (h:ℕ) :
      (pack p a c v h).2 ≡ v.val [ZMOD (p^a:ℕ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,pack]
    simp
  have h := force hp ha L dx ((work j e s).trans (work i e r).symm)
  have g : (e.val:ℤ) ≡ f.val [ZMOD (p^a:ℕ)] :=
    (work i e r).symm.trans (h.symm.trans (work k f t))
  have gd : e.val ≡ f.val [MOD p^a] := by exact_mod_cast g
  exact Fin.ext (gd.eq_of_lt_of_lt e.isLt f.isLt)

def det3 (i j k:Fin 3) (r s t:ℕ) :=
  ((j.val:ℤ)-i.val)*(t-r:ℤ) ≡ ((s:ℤ)-r)*((k.val:ℤ)-i.val) [ZMOD 3]

theorem high {i j k:Fin 3} {e:Fin (3^a)} {r s t:ℕ}
    (L:Flat 3 (3^(a+1):ℕ) (pack 3 a i e r) (pack 3 a j e s) (pack 3 a k e t)) :
    det3 i j k r s t := by
  rw [pow_succ,Nat.cast_mul] at L
  have H : Flat (3:ℕ) (3:ℕ) ((i.val:ℤ),r) ((j.val:ℤ),s) ((k.val:ℤ),t) :=
    shrink (u:=1) (v:=(3^a:ℕ)) one_ne_zero (by positivity)
      (by rw [one_mul]; exact L) (by simp [pack]) (by simp [pack];ring)
      (by simp [pack]) (by simp [pack];ring)
  have h := (plane_line Nat.prime_three _ _ _).mp H.line
  unfold det3
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simpa only [Int.cast_sub,Int.cast_mul] using h

end Torus.Duplex
