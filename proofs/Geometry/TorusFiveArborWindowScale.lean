import TorusFiveArborWindowLine
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

theorem scale (X Y Z U V R W:ℤ):
    Line m (p^(b+1)) (X,W+p*U) (Y,W+p*V) (Z,W+p*R) ↔
    Line m (p^b) (X,U) (Y,V) (Z,R):=by
  simp only [Line,Nat.cast_pow,pow_succ' (p:ℤ),add_sub_add_left_eq_sub,←mul_sub]
  have np:=Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  constructor
  · rintro ⟨i,j,x,y,D,H,G,K⟩
    by_cases Q:(p:ℤ)∣y
    · obtain ⟨t,rfl⟩:=Q
      rw [mul_left_comm] at H K
      exact ⟨i,j,x,t,D,Int.ModEq.mul_left_cancel' np H,G,Int.ModEq.mul_left_cancel' np K⟩
    have pr:=Nat.prime_iff_prime_int.mp (Fact.out:p.Prime)
    have L:=(H.of_mul_right _).dvd_iff.mp (dvd_mul_right _ _)
    have M:=(K.of_mul_right _).dvd_iff.mp (dvd_mul_right _ _)
    obtain ⟨i,rfl⟩:=(pr.dvd_or_dvd L).resolve_right Q
    obtain ⟨j,rfl⟩:=(pr.dvd_or_dvd M).resolve_right Q
    rw [mul_assoc (p:ℤ)] at H K
    rw [mul_comm (p:ℤ) i,mul_assoc] at D
    rw [mul_comm (p:ℤ) j,mul_assoc] at G
    exact ⟨i,j,p*x,y,D,Int.ModEq.mul_left_cancel' np H,G,Int.ModEq.mul_left_cancel' np K⟩
  rintro ⟨i,j,x,y,D,H,G,K⟩
  exact ⟨i,j,x,p*y,D,by rw [mul_left_comm i];exact H.mul_left',G,
    by rw [mul_left_comm j];exact K.mul_left'⟩

def digit (p:ℕ) (Y:ι→ℤ) (i:ι):ZMod p:=(Y i:ZMod p)
def tail (p:ℕ) (Y:ι→ℤ) (i:ι):ℤ:=Y i/p

theorem restore (p:ℕ) [Fact p.Prime] (Y:ι→ℤ) (i:ι):
    Y i=(digit p Y i).val+(p:ℤ)*tail p Y i:=by
  unfold digit tail
  rw [ZMod.val_intCast]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem descend (J:digit p Y j=digit p Y i) (K:digit p Y l=digit p Y i):
    Line m (p^(b+1)) (X i,Y i) (X j,Y j) (X l,Y l) ↔
    Line m (p^b) (X i,tail p Y i) (X j,tail p Y j) (X l,tail p Y l):=by
  rw [restore p Y i,restore p Y j,restore p Y l,J,K]
  exact scale _ _ _ _ _ _ _

#print axioms descend

end Torus.Branch
