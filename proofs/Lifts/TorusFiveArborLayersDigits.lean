import TorusFiveArborLayersComplete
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

def Spaced (m n p h:ℕ) (F G:ι→Point) (V:Finset ι):Prop:=
  ∀(u:Play m) (v:Play n),∀x∈V,∀y∈V,hit u (F x)=1 → hit v (G x)=1 →
    hit u (F y)=1 → hit v (G y)=1 → (F x).2≡(F y).2 [ZMOD ↑(p^h:ℕ)] → x=y

noncomputable def group (p:ℕ) (F:ι→Point) (V:Finset ι) (i:ℕ):Finset ι:=
  V.filter fun x=>digit p (F x).2=i

noncomputable def child (p:ℕ) (F:ι→Point) (V:Finset ι) (i l:ℕ):Finset ι:=
  (group p F V i).filter fun x=>digit p (F x).1=l

def trim (p:ℕ) (F:ι→Point) (x:ι):Point:=((F x).1/p,(F x).2/p)

theorem Spaced.lower (H:Spaced (p*m) n p (h+1) F G V)
    (R:Root p (p*m)) (i:ℕ) (L:l<p):Spaced m n p h (trim p F) G (child p F V i l):=by
  intro u v x I y J U W B C E
  obtain ⟨I,Q⟩:=mem_filter.mp I
  obtain ⟨I,T⟩:=mem_filter.mp I
  obtain ⟨J,M⟩:=mem_filter.mp J
  obtain ⟨J,N⟩:=mem_filter.mp J
  apply H (grow R l u) v x I y J _ W _ C
  · rw [pow_succ',split_test R.pos]
    exact ⟨T.trans N.symm,E⟩
  · rw [grow_hit R _ _ L,ite_eq_left Q]
    exact U
  rw [grow_hit R _ _ L,ite_eq_left M]
  exact B

theorem tally_eq (u:Play m) (v:Play n) (F G:ι→Point) (V:Finset ι):
    tally m n F G V u v=
      ((V.filter fun x=>hit u (F x)=1 ∧ hit v (G x)=1).card:ℤ):=by
  rw [tally,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rcases Bell.bit u (F x) with P|P <;>rcases Bell.bit v (G x) with Q|Q <;>simp [P,Q]

theorem Spaced.one (hp:0<p) (H:Spaced m n p 1 F G V) (u:Play m) (v:Play n) (i:ℕ):
    tally m n F G (group p F V i) u v≤1:=by
  rw [tally_eq]
  norm_cast
  apply card_le_one.mpr
  intro x I y J
  obtain ⟨I,P,Q⟩:=mem_filter.mp I
  obtain ⟨I,K⟩:=mem_filter.mp I
  obtain ⟨J,B,C⟩:=mem_filter.mp J
  obtain ⟨J,T⟩:=mem_filter.mp J
  apply H u v x I y J P Q B C
  rw [pow_one]
  exact (digit_eq hp _ _).mp (K.trans T.symm)

end Layers


end Rect

end Torus.Projection.Energy.Fill
