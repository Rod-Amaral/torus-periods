import TorusFiveArborDoubleBlock
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {x y z:Item (dims r s)}

def Board (h:ℕ) (f:Item (dims r s)→Point):Prop:=
  ∀x d,Match (dims r s d) (dims r s d^power h d) (f x) (pt h x d)

theorem build (K:Factors (dims r s)) (h:ℕ):∃f:Item (dims r s)→Point,Board h f:=by
  choose f H using fun x:Item (dims r s)=>K.assemble (length h) (pt h x)
  refine ⟨f,fun x d=>⟨(H x d).1,(H x d).2.of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow _ ?_))⟩⟩
  unfold power length
  split <;>omega

def high (r s h:ℕ):ℕ:=9*(r*s)^length h

theorem divisor (r s h:ℕ) (d:Site):dims r s d^power h d∣high r s h:=by
  unfold high
  fin_cases d
  · exact dvd_mul_right 9 _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right r s) (length h)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_left s r) (length h)) _

theorem Board.cap {f:Item (dims r s)→Point} (T:Board h f) (L:size (dims r s)≤2^h):
    Cap (size (dims r s)) (high r s h) f:=by
  intro x y z A B C H
  apply block L A B C
  intro d
  have U:=Int.ofNat_dvd.mpr (factor (dims r s) d)
  have V:=Int.ofNat_dvd.mpr (divisor r s h d)
  obtain ⟨a,b,c,e,P,Q,R,S⟩:=H
  exact line_congr (T x d).1 (T x d).2 (T y d).1 (T y d).2 (T z d).1 (T z d).2
    ⟨a,b,c,e,P.of_dvd U,Q.of_dvd V,R.of_dvd U,S.of_dvd V⟩

theorem nine (C:Nat.Coprime 3 (r*s)) (h:ℕ):(high r s h).factorization 3=2:=by
  have N:0<r*s:=by
    by_contra! R
    rw [Nat.eq_zero_of_le_zero R] at C
    norm_num at C
  rw [high,Nat.factorization_mul (by decide) (Nat.pow_pos N).ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp (C.pow_right _)),
    add_zero,show 9=(3:ℕ)^2 by decide,Nat.Prime.factorization_pow Nat.prime_three]
  simp

#print axioms Board.cap
#print axioms nine

end Torus.Projection.Box.Cycle.Pattern.Anchor
