import TorusFiveArborOrbitRayGlobal

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type}  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

def joint (n q:ℕ) (f:I→Point) (a b:ℤ) (i:I):Prop:=
  (f i).1 ≡ a [ZMOD n] ∧ (f i).2 ≡ b [ZMOD q]

def loadAt (n q:ℕ) (V:Finset I) (f:I→Point) (a b:ℤ) :=
  (V.filter (joint n q f a b)).card

def tiltLoad (n:ℕ) (V:Finset I) (f:I→Point) (c a:ℤ) :=
  (V.filter fun i=>(f i).1-c*(f i).2 ≡ a [ZMOD n]).card

def Calm (m:ℕ) (V:Finset I) (f:I→Point):Prop:=
  ∀ c a:ℤ,2∣tiltLoad m V f c a

theorem point_step (hn:0<n) (x y a b:ℤ):
    (∑ c:Q, (if x-(n:ℤ)*c.val*y ≡ a-(n:ℤ)*c.val*b [ZMOD (n*q:ℕ)] then 1 else 0 : ℕ))=
    q*(if x≡a [ZMOD (n*q:ℕ)] ∧ y≡b [ZMOD q] then 1 else 0)+
      (if x≡a [ZMOD n] ∧ ¬y≡b [ZMOD q] then 1 else 0):=by
  by_cases e:x≡a [ZMOD n]
  · obtain ⟨z,ez⟩:=e.symm.dvd
    have X:x=a+n*z:=by omega
    have J (c:Q):x-(n:ℤ)*c.val*y ≡ a-(n:ℤ)*c.val*b [ZMOD (n*q:ℕ)] ↔
        (z:Q)-c*((y:Q)-b)=0-c*0:=by
      have T:(x-(n:ℤ)*c.val*y)=(a-(n:ℤ)*c.val*b)+n*(z-c.val*(y-b)):=by rw [X];ring
      rw [T,Nat.cast_mul]
      have N:(n:ℤ)≠0:=by omega
      rw [Int.modEq_iff_dvd,sub_add_cancel_left,dvd_neg,mul_dvd_mul_iff_left N]
      rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_zero,
        mul_zero,sub_zero]
    have K:x≡a [ZMOD (n*q:ℕ)] ↔ (z:Q)=0:=by simpa using J 0
    simp_rw [J]
    rw [one_probe 0 0]
    have Y:y≡b [ZMOD q] ↔ (y:Q)=b:=(ZMod.intCast_eq_intCast_iff ..).symm
    simp only [K,e,Y,Ne,sub_eq_zero,true_and]
  have F (c:Q):¬ x-(n:ℤ)*c.val*y ≡ a-(n:ℤ)*c.val*b [ZMOD (n*q:ℕ)]:=by
    intro h
    have h':=h.of_dvd (show (n:ℤ)∣(n*q:ℕ) by rw [Nat.cast_mul];exact dvd_mul_right ..)
    rw [←ZMod.intCast_eq_intCast_iff] at e h'
    simp [Int.cast_sub,Int.cast_mul] at h'
    contradiction
  have K:¬x≡a [ZMOD (n*q:ℕ)]:=fun h=>e (h.of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right ..))
  simp only [F,e,K,false_and,↓reduceIte,sum_const_zero,mul_zero,add_zero]

end
end Torus.OrbitRay
