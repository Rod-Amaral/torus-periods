import TorusFiveArborBellDown
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

theorem lift_pair (hp:p.Prime) (hq:q.Prime) (N:p≠q) (P:p∣m) (Q:q∣m) (M:0<m) (K:2≤k):
    ∃(ι:Type) (V:Finset ι) (f:ι→Point),Fits m k f V ∧
      V.card+(p+q-2)=m*k ∧ ¬FullCount m k f V:=by
  have C:=(Nat.coprime_primes hp hq).mpr N
  obtain ⟨r,G⟩:=C.mul_dvd_of_dvd_of_dvd P Q
  rw [mul_comm] at G
  subst m
  have R:0<r:=Nat.pos_of_ne_zero (by intro Z;rw [Z,zero_mul] at M;omega)
  have L:=Nat.mul_pos hp.pos hq.pos
  obtain ⟨α,S,z,H,A,B⟩:=at_pair hp hq C K
  refine ⟨_,addColumns r (p*q) k S,larger r k z,H.up R L,?_,fun T=>B (lower R L T)⟩
  have:=larger_size R (p*q) k S
  omega

def Universal (m k d:ℕ):Prop:=
  ∀(ι:Type)(f:ι→Point)(V:Finset ι),m*k≤V.card+d → Fits m k f V → FullCount m k f V

theorem sharp (hm:0<m) (K:2≤k):Universal m k d ↔ Thin m d:=by
  refine ⟨?_,fun B _ _ _ J H=>repair_all hm B J H⟩
  intro H p q hp hq P Q N
  obtain ⟨α,S,z,A,B,C⟩:=lift_pair hp hq N P Q hm K
  by_contra W
  exact C (H _ _ _ (by omega) A)

end Bell


end Rect

end Torus.Projection.Energy.Fill
