import TorusFiveFairBoard
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

theorem raise {i j k:ℤ} {u v w:ZMod p}
    (hj:j ≡ i [ZMOD m]) (hk:k ≡ i [ZMOD m])
    (hl:Line p n (loc u (i/m)) (loc v (j/m)) (loc w (k/m))) :
    Line p (m*n) (loc u i) (loc v j) (loc w k) := by
  obtain ⟨r,s,z,y,hx,hy,hz,hw⟩ := hl
  have lift {f l:ℤ} (h:f ≡ i [ZMOD m])
      (hd:f/m - i/m ≡ l*y [ZMOD n]) : f-i ≡ l*((m:ℤ)*y) [ZMOD (↑(m*n:ℕ):ℤ)] := by
    have d := Int.emod_add_mul_ediv f m
    have e := Int.emod_add_mul_ediv i m
    unfold Int.ModEq at h
    rw [h] at d
    have h' : f-i = (m:ℤ)*(f/m-i/m) := by linear_combination e-d
    rw [h',Nat.cast_mul,mul_left_comm l]
    exact hd.mul_left'
  exact ⟨r,s,z,m*y,hx,lift hj hy,hz,lift hk hw⟩

theorem twin {s r z:ℤ} {x y:ZMod p} (eq : (s:ZMod n)=r) :
    Line p n (loc x s) (loc x r) (loc y z) :=
  ⟨0,1,(y.val:ℤ)-x.val,z-s,by simp [loc],by
    simp only [loc,zero_mul,← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_zero,eq,sub_self],
    by simp [loc], by simp [loc]⟩

theorem double_end {s r z:ℤ} {x y:ZMod p} (eq : (r:ZMod n)=z) :
    Line p n (loc x s) (loc y r) (loc y z) :=
  ⟨1,1,(y.val:ℤ)-x.val,r-s,by simp [loc],by simp [loc],by simp [loc],by
    simp only [loc,one_mul,← ZMod.intCast_eq_intCast_iff,Int.cast_sub,eq]⟩

theorem turned {s r z:ℤ} {x y:ZMod p} (eq : (s:ZMod n)=z) :
    Line p n (loc x s) (loc y r) (loc x z) :=
  ⟨1,0,(y.val:ℤ)-x.val,r-s,by simp [loc],by simp [loc],by simp [loc],by
    simp only [loc,zero_mul,← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_zero,eq,sub_self]⟩

def Board.S (F:Board a b t) (i:Ix t) : ZMod (2^a) := F.h i
def Board.E (F:Board a b t) (i:Ix t) : ZMod (3^b) := F.h i
def Board.tiny (F:Board a b t) (i:Ix t) : Point := loc i.2.2 (F.h i / (3^b:ℕ))

variable {F:Board a b t} {i j k:Ix t}

theorem forbid (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (label:i.1=j.1 ∨ i.1=k.1 ∨ j.1=k.1)
    (L:Line 2 (2^a) (loc i.2.1 (F.h i)) (loc j.2.1 (F.h j)) (loc k.2.1 (F.h k)))
    (e:F.E j=F.E i) (f:F.E k=F.E i)
    (M:Line 3 3 (F.tiny i) (F.tiny j) (F.tiny k)) : False := by
  have g : Line 3 (3^(b+1)) (loc i.2.2 (F.h i)) (loc j.2.2 (F.h j)) (loc k.2.2 (F.h k)) := by
    rw [pow_succ]
    exact raise ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp f) M
  obtain ⟨h,r,s⟩ := F.ok i j k ij ik jk L g
  tauto

theorem at_most_four {ι:Type} [Fintype ι] (g:ι → Point) (good:Cap 3 3 g) :
    Fintype.card ι ≤ 4 := by
  have e := (Fintype.equivFin ι).symm
  have H := le_tau (m:=3) (n:=3) (k:=Fintype.card ι) (by decide)
    ⟨fun i => g (e i),fun _ _ _ ij ik jk => good _ _ _ (e.injective.ne ij)
      (e.injective.ne ik) (e.injective.ne jk)⟩
  rw [plane _ Nat.prime_three (by decide)] at H
  exact H
end Torus.Duplex.Fair
