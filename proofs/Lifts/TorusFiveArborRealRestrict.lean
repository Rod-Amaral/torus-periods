import TorusFiveArborRealJoin
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem separate (hn:0<n) (co:m.Coprime r) :
    ∃a b:ℕ,a*b=n ∧ (m*a).Coprime (r*b):=by
  let G (x:ℕ):=x∣n ∧ m.Coprime x
  let b:=Nat.findGreatest G n
  have B:G b:=Nat.findGreatest_spec (P:=G) hn ⟨one_dvd _,Nat.coprime_one_right _⟩
  have U:=Nat.pos_of_dvd_of_pos B.1 hn
  obtain ⟨a,E⟩:=B.1
  refine ⟨a,b,by rw [mul_comm];exact E.symm,(co.mul_right B.2).mul_left ?_⟩
  apply Nat.coprime_of_dvd
  intro p P X Y
  have L:b*p∣n:=by rw [E];exact Nat.mul_dvd_mul_left _ X
  have C:=((co.mul_right B.2).of_dvd (dvd_refl m) Y)
  have T:b*p≤b:=Nat.le_findGreatest (P:=G) (Nat.le_of_dvd hn L) ⟨L,B.2.mul_right C⟩
  exact (lt_mul_of_one_lt_right U P.one_lt).not_ge T

theorem on_slice (co:m.Coprime r) (hn:0<n) (H:Cap (m*r) n f)
    (S:Slice m f V):Cap r n (fun i:V=>f i):=by
  obtain ⟨a,b,E,A⟩:=separate hn co
  obtain ⟨t,c,S⟩:=S
  have T (i j:V):(f j).1-(f i).1≡((f j).2-(f i).2)*t [ZMOD m]:=by
    have X:=Int.ModEq.sub (S j.val j.2) (S i.val i.2)
    rwa [add_sub_add_right_eq_sub,←mul_sub,mul_comm t] at X
  intro i j k X Y Z L
  apply H _ _ _ (Subtype.val_injective.ne X) (Subtype.val_injective.ne Y) (Subtype.val_injective.ne Z)
  rw [←E,Torus.split A]
  refine ⟨⟨(f j).2-(f i).2,(f k).2-(f i).2,t,1,T i j,by simp,T i k,by simp⟩,?_⟩
  obtain ⟨u,v,x,y,C,D,G,K⟩:=L
  have J:(b:ℤ)∣n:=Int.ofNat_dvd.mpr (E ▸ dvd_mul_left _ _)
  exact ⟨u,v,x,y,C,D.of_dvd J,G,K.of_dvd J⟩

end Genuine

end Torus.Projection.Energy.Fill
