import TorusFiveArborOrbitRayQuotaAll
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem column_unique {f:Fin t×Fin m→Point} (M:0<m) (T:3≤t) (hf:Separate m n f):
    Function.Injective (fun i=>(i.1,((f i).1:ZMod m))):=by
  let _ : NeZero m:=⟨M.ne'⟩
  intro i j e
  apply Tall.uniform T hf (fun i=>((f i).1:ZMod m)) _ (Prod.mk.inj e).2 (Prod.mk.inj e).1
  intro d i hi j hj k hk
  have eq (z) (hz:z∈part univ (fun i=>((f i).1:ZMod m)) d):
      (f z).1≡(f i).1 [ZMOD (m:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((mem_part.mp hz).2.trans (mem_part.mp hi).2.symm)
  exact ⟨(f j).2-(f i).2,(f k).2-(f i).2,0,1,
    by simpa using (eq _ hj).sub_right (f i).1,by simp,
    by simpa using (eq _ hk).sub_right (f i).1,by simp⟩

theorem project_labels (R:0<r) (M:0<m) (T:3≤t)
    (C:(r*s).Coprime (m*n)) (D:h∣s*n) (L:Labels (r*m) h t):Labels r s t:=by
  let _ : NeZero r:=⟨R.ne'⟩
  let _ : NeZero m:=⟨M.ne'⟩
  obtain ⟨f,H⟩:=L
  let V:=ZMod.chineseRemainder (C.of_dvd_left (dvd_mul_right ..) |>.of_dvd_right
    (dvd_mul_right ..):Nat.Coprime r m)
  let g (i:Fin t×Fin (r*m)):= (i.1,V ((f i).1:ZMod (r*m)))
  have B:Function.Bijective g:=by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j e=>column_unique (Nat.mul_pos R M) T H (Prod.ext (Prod.mk.inj e).1
      (V.injective (Prod.mk.inj e).2)),by simp [ZMod.card]⟩
  let e:Fin r ≃ ZMod r:=(Fintype.equivFinOfCardEq (α:=ZMod r) (n:=r) (ZMod.card r)).symm
  let x (i:Fin t × Fin r):=(Equiv.ofBijective g B).symm (i.1,e i.2,0)
  have E (i:Fin t×Fin r):g (x i)=(i.1,e i.2,0):=(Equiv.ofBijective g B).apply_symm_apply _
  have J:Function.Injective x:=by
    intro i j P
    have W:=(E i).symm.trans ((congrArg g P).trans (E j))
    exact Prod.ext (Prod.mk.inj W).1 (e.injective (Prod.mk.inj (Prod.mk.inj W).2).1)
  have U (i:Fin t×Fin r):((f (x i)).1:ZMod m)=0:=by
    have W:=(Prod.mk.inj (E i)).2
    change V ((f (x i)).1:ZMod (r*m))=(e i.2,0) at W
    rw [map_intCast] at W
    exact (Prod.mk.inj W).2
  have Y (i:Fin t×Fin r):(x i).1=i.1:=(Prod.mk.inj (E i)).1
  let F:=f ∘ x
  refine ⟨F,?_⟩
  intro i j k ij ik jk L
  have K:Line m n (F i) (F j) (F k):=by
    have O (z:Fin t×Fin r):(F z).1≡(F i).1 [ZMOD (m:ℕ)]:=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp ((U z).trans (U i).symm)
    exact ⟨(F j).2-(F i).2,(F k).2-(F i).2,0,1,
      by simpa using (O j).sub_right (F i).1,by simp,
      by simpa using (O k).sub_right (F i).1,by simp⟩
  obtain ⟨a,b,c,d,A,B,X,W⟩:=(Torus.split C _ _ _).mpr ⟨L,K⟩
  have V:=H _ _ _ (J.ne ij) (J.ne ik) (J.ne jk)
    ⟨a,b,c,d,A,B.of_dvd (Int.ofNat_dvd.mpr D),X,W.of_dvd (Int.ofNat_dvd.mpr D)⟩
  rwa [Y,Y,Y] at V

end Torus.High
