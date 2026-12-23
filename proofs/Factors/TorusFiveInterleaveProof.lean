import TorusFiveInterleaveOdd
namespace Torus.Interleave
open Digits
variable {a p k t x y z r s n : ℕ} {e g v : ℕ} {w : ℕ}

theorem prime_obstruction (hp:p.Prime) (hr:r<p) (hs:s<p) (hw:w<p)
    (u:lockstep t x y z r s) (v:lockstep t y z x s w) (g:lockstep t z x y w r)
    (L:aligned p t x y z r s w) : False := by
  induction t generalizing x y z with
  | zero =>
    have ne {i j c d f:ℕ} (a:lockstep 0 c d f i j) (hi:i<p) (hj:j<p) :
        i%p≠j%p := by
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
      exact fun q => (Nat.lt_irrefl _) (a q 0 le_rfl (by simp)).1
    exact distinct_low (a:=1) (b:=1) hp le_rfl le_rfl (ne u hr hs) (ne g hw hr).symm (ne v hs hw) L
  | succ t ih =>
    have f1 := agree hp hr hs u L
    have f2 := agree hp hs hw v (w:=r) (show aligned p (t+1) y z x s w r from Flat.rotate L)
    have f3 := agree hp hw hr g (w:=s) (show aligned p (t+1) z x y w r s from Flat.rotate (Flat.rotate L))
    have h : x%2=y%2 := by omega
    have b := f1 h
    have c := h.symm.trans b
    exact ih (unpack u h b) (unpack v c h.symm) (unpack g b.symm c.symm) (remove_bit hp L h b)

abbrev Group (a p:ℕ) := Fin 2 × Fin (2^a) × Fin p
def binary (t:ℕ) (u:Group a p) : Point := mark a t u.1.val u.2.1.val u.2.2.val
def letter (u:Group a p) := pack u.1.val u.2.1.val
def primePart (t:ℕ) (u:Group a p) : Point := code p (t+1) (letter u) u.2.2.val

variable {i j l:Group a p}

theorem distinct (ne:i≠j) (e:i.1.val=j.1.val) (c:i.2.1.val=j.2.1.val) :
    i.2.2.val≠j.2.2.val := fun h =>
  ne (Prod.ext (Fin.ext e) (Prod.ext (Fin.ext c) (Fin.ext h)))

theorem guard (ha:0<a) (large:p≤2^t) (ij:i≠j) (il:i≠l) (jl:j≠l)
    (binaryLine:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary t i) (binary t j) (binary t l)) :
    lockstep (t+1) (letter i) (letter j) (letter l) i.2.2.val j.2.2.val :=
  make_lock ha large i.1.isLt j.1.isLt l.1.isLt i.2.1.isLt j.2.1.isLt l.2.1.isLt i.2.2.isLt l.2.2.isLt
    (distinct ij) (distinct il) (distinct jl) binaryLine

theorem clear (hp:p.Prime) (ha:0<a) (large:p≤2^t) (ij:i≠j) (il:i≠l) (jl:j≠l)
    (B:Line (2^a) (2^(2*a-1)) (binary t i) (binary t j) (binary t l))
    (P:Line p (p^(t+2)) (primePart t i) (primePart t j) (primePart t l)) : False := by
  obtain ⟨d,e,m,n,x,y,z,w⟩ := B
  simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
  have H : Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary t i) (binary t j) (binary t l) :=
    ⟨d*m,d*n,e*m,e*n,x.symm,y.symm,z.symm,w.symm,by ring⟩
  apply prime_obstruction hp i.2.2.isLt j.2.2.isLt l.2.2.isLt
    (guard ha large ij il jl H) (guard ha large jl ij.symm il.symm H.rotate)
    (guard ha large il.symm jl.symm ij H.rotate.rotate)
  obtain ⟨d,e,m,n,x,y,z,w⟩ := P
  rw [Int.natCast_pow] at y w
  unfold aligned
  rw [pow_one]
  exact ⟨d*m,d*n,e*m,e*n,x.symm,y.symm,z.symm,w.symm,by ring⟩

#print axioms prime_obstruction
#print axioms clear
end Torus.Interleave
