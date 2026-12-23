import TorusFiveArborFillAssemble
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Near

theorem exclude (A:Apart p a P Q) (B:Pass (p^a) t c P) (C:Pass (p^a) t c Q):False:=by
  have K:∀j≤a,(p:ℤ)^j∣Q.1-P.1:=by
    intro j J
    induction j with
    | zero=>simp
    | succ j ih=>
      have D:=A.2 j J (ih (by omega))
      have G:Q.1-P.1≡t*Q.2+c-(t*P.2+c) [ZMOD ↑(p^a:ℕ)]:=Int.ModEq.sub C B
      rw [add_sub_add_right_eq_sub,←mul_sub,Nat.cast_pow] at G
      exact (G.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr (dvd_mul_of_dvd_right D t)
  exact A.1 (K _ le_rfl)

def Clean (p a:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∀i∈V,∀j∈V,i≠j → Apart p a (f i) (f j)

theorem nearest (C:Clean p a f V) (M:∀i∈V,¬(p:ℤ)^a∣(f i).1-x) :
    ∃y:ℤ,∀i∈V,Apart p a (x,y) (f i) :=by
  rcases V.eq_empty_or_nonempty with E|⟨u,U⟩
  · rw [E];simp
  let R (d:ℕ):=∃i∈V,(p:ℤ)^d∣(f i).1-x
  let h:=Nat.findGreatest R a
  obtain ⟨j,J,T⟩:=(Nat.findGreatest_spec (P:=R) (Nat.zero_le a) ⟨u,U,by simp⟩ : R h)
  refine ⟨(f j).2,?_⟩
  intro i I
  refine ⟨M _ I,?_⟩
  intro b B L
  by_cases Z:j=i
  · subst j;simp
  have H:b≤h:=Nat.le_findGreatest (P:=R) B.le ⟨i,I,L⟩
  apply (C j J i I Z).2 b B
  exact (sub_sub_sub_cancel_right (f i).1 (f j).1 x) ▸
    dvd_sub (show (p:ℤ)^b ∣ (f i).1-x from L) ((pow_dvd_pow _ H).trans T)

theorem empty_slot (hp:p.Prime) (J:V.card<p^a*2) (f:ι→Point) (g:ι→Bool) :
    ∃(x:ℤ) (b:Bool),∀i∈V,g i=b → ¬(p:ℤ)^a∣(f i).1-x := by
  let _:NeZero (p^a):=⟨(Nat.pow_pos hp.pos).ne'⟩
  let F:=fun i=>(((f i).1:ZMod (p^a)),g i)
  have L:(V.image F).card < (univ:Finset (ZMod (p^a) × Bool)).card:=by
    simpa only [card_univ,Fintype.card_prod,ZMod.card,Fintype.card_bool] using
      (show (V.image F).card<Fintype.card (ZMod (p^a) × Bool) by simpa using card_image_le.trans_lt J)
  obtain ⟨⟨x,b⟩,_,W⟩:=exists_mem_notMem_of_card_lt_card L
  refine ⟨x.val,b,?_⟩
  intro i I E A
  apply W
  refine mem_image.mpr ⟨i,I,Prod.ext ?_ E⟩
  change ((f i).1:ZMod (p^a))=x
  have G:(x.val:ℤ)≡(f i).1 [ZMOD ↑(p^a:ℕ)]:=Int.modEq_iff_dvd.mpr (by rwa [Nat.cast_pow])
  simpa using ((ZMod.intCast_eq_intCast_iff _ _ _).mpr G).symm

end Torus.Projection.Energy.Fill
