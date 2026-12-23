import TorusFiveArborRectBest
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

structure Root (p m:ℕ):Prop where
  pos:0<p
  divides:p∣m
  test:∀d:ℕ,d∣m → d=1 ∨ p∣d

theorem root_power (hp:p.Prime) (a:ℕ):Root p (p*p^a) where
  pos:=hp.pos
  divides:=dvd_mul_right _ _
  test:=by
    intro d D
    rw [←pow_succ'] at D
    obtain ⟨j,_,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
    by_cases J:j=0
    · exact .inl (by simp [J])
    exact .inr (dvd_pow_self _ J)

def patch (R:Root p m) (u w:Play m) (i:ℕ):Play m:=by
  refine ⟨fun y=>if digit p y=i then w.val y else u.val y,?_⟩
  intro d D x y Q
  rcases R.test _ D with E|E
  · rw [E];simp [Int.modEq_iff_dvd]
  have K:digit p x=digit p y:=(digit_eq R.pos x y).mpr
    (Q.of_dvd (Int.natCast_dvd_natCast.mpr E))
  dsimp only
  rw [K]
  split
  · exact w.property _ D _ _ Q
  exact u.property _ D _ _ Q

theorem patch_hit (R:Root p m) (u w:Play m) (i:ℕ) (A:Point):
    hit (patch R u w i) A=if digit p A.2=i then hit w A else hit u A:=by
  by_cases E:digit p A.2=i <;>simp [patch,hit,E]

theorem Span.independent (H:Span m n D) (R:Root p m) (u v w:Play m) (N:i≠j) (y:Play n):
    D (patch R u v i) y+D (patch R u w j) y=
    D u y+D (patch R (patch R u v i) w j) y:=by
  induction H with
  | zero=>rfl
  | unit A B=>
    simp only [atom,patch_hit]
    split_ifs <;> omega
  | add _ _ h g=>dsimp;omega
  | sub _ _ h g=>dsimp;omega

theorem Span.split (H:Span m n D) (R:Root p m) (u v:Play m) (y:Play n):
    (∑i∈range p,(D (patch R u v i) y-D u y))=D v y-D u y:=by
  induction H with
  | zero=>simp
  | unit A B=>
    have F (i:ℕ):atom m n A B (patch R u v i) y-atom m n A B u y=
        if digit p A.2=i then atom m n A B v y-atom m n A B u y else 0:=by
      simp only [atom,patch_hit]
      split <;>simp
    simp only [F,sum_ite_eq,mem_range,ite_eq_left (digit_lt R.pos _)]
  | add _ _ h g=>
    simp only [add_sub_add_comm,sum_add_distrib,h,g]
  | sub _ _ h g=>
    simp only [sub_sub_sub_comm,sum_sub_distrib,h,g]

end Rect

end Torus.Projection.Energy.Fill
