import TorusFiveArborPoolAddress
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

variable {f₁ f₂:ι→ℕ}

def Partial (p m d:ℕ) (I:Finset ι) (F:ι→Point):Prop:=
  ∀i∈I,∀j∈I,
    ((F i).1≡(F j).1 [ZMOD (p:ℤ)^m] → i=j) ∧
    ∀s:ℕ,(F i).1≡(F j).1 [ZMOD (p:ℤ)^s] → (F i).2≡(F j).2 [ZMOD (p:ℤ)^(s+d)]

theorem digits (P:Lip p z) (X:x₀<p^a) (Y:y₀<p^a) (u v:ℕ) (s d:ℕ)
    (Q:(actual p a d z x₀ u).1≡(actual p a d z y₀ v).1 [ZMOD (p:ℤ)^s]):
    (actual p a d z x₀ u).2≡(actual p a d z y₀ v).2 [ZMOD (p:ℤ)^(s+d)]:=by
  rw [(actual_xy p a d z x₀ u).1,(actual_xy p a d z y₀ v).1] at Q
  rw [(actual_xy p a d z x₀ u).2,(actual_xy p a d z y₀ v).2,add_comm s,pow_add]
  apply Int.ModEq.mul_left'
  rcases le_total s a with T|T
  · have R (i:ℕ) (x:ℤ):(i:ℤ)+(p:ℤ)^a*x≡i [ZMOD (p:ℤ)^s]:=
      (show (i:ℤ)+(p:ℤ)^a*x≡i [ZMOD (p:ℤ)^a] by simp).of_dvd (pow_dvd_pow _ T)
    exact (R _ _).trans ((R _ _).symm.trans (Q.trans ((R _ _).trans (R _ _).symm)))
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le T
  have E:x₀=y₀:=first (z:=z) (k:=k) X Y u v Q
  subst y₀
  have K:=(last (x₀:=x₀) (a:=a) (k:=k) (u:=u) (v:=v) P Q)
  rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,←mul_sub,pow_add]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (P (Int.modEq_iff_dvd.mp K)) _)

theorem Layout.partial_map (O:Layout p k I f₁ f₂) (P:Lip p z) (A:k≤a) (d:ℕ):
    Partial p (a+k) d I (fun i=>actual p a d z (f₁ i) (f₂ i)):=by
  have R (i:ι) (X:i∈I):f₁ i<p^a:=(O.row _ X).trans_le
    (Nat.pow_le_pow_right (prime p).pos A)
  intro i X j Y
  refine ⟨?_,fun s=>digits P (R _ X) (R _ Y) _ _ s d⟩
  intro Q
  rw [(actual_xy p a d z (f₁ i) (f₂ i)).1,(actual_xy p a d z (f₁ j) (f₂ j)).1] at Q
  have E:=first (z:=z) (k:=k) (R _ X) (R _ Y) (f₂ i) (f₂ j) Q
  rw [←E] at Q
  have T:=last (a:=a) (k:=k) (x₀:=f₁ i) (u:=f₂ i) (v:=f₂ j) P Q
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at T
  exact Classical.byContradiction (fun N=>O.unique i X j Y N E (T.eq_of_lt_of_lt (O.col _ X) (O.col _ Y)))

#print axioms Layout.partial_map

end Lift

end SectionLine

end Torus.Compression
