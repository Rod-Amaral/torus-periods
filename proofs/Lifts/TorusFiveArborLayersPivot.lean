import TorusFiveArborLayersDigits
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

theorem change_one (R:Root p (p*m)) (X:Play (p*m)) (i:ℕ) (L:l<p)
    (F G:ι→Point) (V:Finset ι) (u:Play m) (v:Play n):
    tally (p*m) n F G V X v-tally (p*m) n F G V (patch R X (grow R l u) i) v=
    tally (p*m) n F G (group p F V i) X v-tally m n (trim p F) G (child p F V i l) u v:=by
  simp only [tally,child,group,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [patch_hit,grow_hit R _ _ L]
  unfold trim
  split_ifs <;>simp

theorem form {T:Play n→ℤ} (R:Root p (p*m)) (i:ℕ) (L:l<p)
    (E:∀u v,Z u v=T v-tally (p*m) n F G V u v)
    (Y:∀v,Z X v=0):
    ∀u v,Rect.branch R Z X 0 i l u v=
      tally (p*m) n F G (group p F V i) X v-tally m n (trim p F) G (child p F V i l) u v:=by
  intro u v
  rw [Rect.branch,piece,Y,ite_self,sub_zero,E,←change_one R X i L]
  have A:=Y v
  rw [E] at A
  omega

theorem clean (hq:q.Prime) {D:Play m→Play (q^b)→ℤ}
    (hm:0<m) (H:Span m (q^b) D) (P:Positive D)
    (L:mass D<m):∃u,∀v,D u v=0:=by
  obtain ⟨u,K⟩:=best P
  have B:=K.cap H hm u
  rw [sub_mul,one_mul] at B
  have R:=P.row u
  have E:row D u=0:=by
    by_contra Z
    have A:=(le_mul_of_one_le_right (Int.natCast_nonneg m) (by omega:1≤row D u))
    omega
  exact ⟨u,missed (Nat.pow_pos hq.pos) (slice_supply hq H P _) E⟩

theorem pivot (R:Root p (p*m)) (P:Positive Z) (W:∀v,Z X v=0):Anchor R Z X 0:=by
  refine ⟨R.pos,?_⟩
  intro i _ u v
  rw [W]
  exact P _ _

end Layers


end Rect

end Torus.Projection.Energy.Fill
