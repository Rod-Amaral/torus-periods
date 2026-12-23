import TorusFiveArborDoubleCycle
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

abbrev Word:=ℕ→Bool

def Fork (h:ℕ) (u v w:Word):Prop:=
  ∃i:Fin h,u i=v i ∧ u i≠w i ∧ ∀j:Fin i.val,u j=v j ∧ u j=w j

def write (r:ℕ) (u:Word):ℕ→ℤ
  | 0=>0
  | n+1=>write r u n+(r:ℤ)^n*(u n).toNat

theorem write_eq (H:∀i:Fin h,u i=v i):write r u h=write r v h:=by
  induction h with
  | zero=>rfl
  | succ h ih=>
    rw [write,write,ih (fun i=>H ⟨i.val,by omega⟩)]
    exact congrArg (fun x:Bool=>write r v h+(r:ℤ)^h*x.toNat) (H ⟨h,by omega⟩)

theorem write_mod (r:ℕ) (u:Word) (T:t≤h):
    write r u h ≡ write r u t [ZMOD (r:ℤ)^t]:=by
  induction h,T using Nat.le_induction with
  | base=>exact .refl _
  | succ h _ ih=>
    rw [write]
    refine Int.ModEq.trans ?_ ih
    rw [Int.modEq_iff_dvd]
    simp only [sub_add_cancel_left,dvd_neg]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem first (r:ℕ) (u:Word) (K:0<h):write r u h ≡ (u 0).toNat [ZMOD r]:=by
  simpa [write] using write_mod r u (show 1≤h from K)

theorem column {x y z:ℤ}
    (Z:0<r) (H:Line r (r^h) (x,write r u h) (y,write r v h) (z,write r w h))
    (F:Fork h u v w):x ≡ y [ZMOD r]:=by
  obtain ⟨i,V,W,J⟩:=F
  have P:write r u i=write r v i:=write_eq (fun j=>(J j).1)
  have Q:write r u i=write r w i:=write_eq (fun j=>(J j).2)
  have D:(r:ℤ)^(i.val+1)∣↑(r^h:ℕ):=by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ i.isLt
  have M (a b:Word) (S:write r a i=write r b i):
      write r b h-write r a h ≡ (r:ℤ)^i.val*((b i).toNat-(a i).toNat:ℤ)
        [ZMOD (r:ℤ)^(i.val+1)]:=by
    have E:=(write_mod r b i.isLt).sub (write_mod r a i.isLt)
    rw [write,write,S,add_sub_add_left_eq_sub,←mul_sub] at E
    exact E
  have B:=M u v P
  rw [V,sub_self,mul_zero,Int.modEq_zero_iff_dvd] at B
  have C:=M u w Q
  have L:(r:ℤ)^i.val∣write r w h-write r u h:=by
    rw [←Int.modEq_zero_iff_dvd]
    exact (C.of_dvd (pow_dvd_pow _ (Nat.le_succ _))).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  have T:=determinant H ((r:ℤ)^(i.val+1)) (dvd_mul_of_dvd_right D _)
    (dvd_mul_of_dvd_left D _) (dvd_mul_of_dvd_left D _)
    (dvd_mul_of_dvd_right B _) (by rw [pow_succ'];exact mul_dvd_mul_left _ L)
  change (r:ℤ)^(i.val+1)∣(y-x)*(write r w h-write r u h)-(z-x)*(write r v h-write r u h) at T
  have R:= (dvd_sub_left (dvd_mul_of_dvd_right B (z-x))).mp T
  have G:=Int.modEq_zero_iff_dvd.mp ((C.mul_left (y-x)).symm.trans (Int.modEq_zero_iff_dvd.mpr R))
  rw [pow_succ,←mul_assoc,mul_comm (y-x)] at G
  rw [mul_assoc,Int.mul_dvd_mul_iff_left (pow_ne_zero i.val (Int.natCast_ne_zero.mpr Z.ne'))] at G
  rw [Int.modEq_iff_dvd]
  cases X:u i <;> cases Y:w i <;> simp [X,Y] at W G
  all_goals first | exact G | simpa only [neg_sub] using dvd_neg.mpr G

#print axioms column

end Torus.Projection.Box.Cycle.Pattern
