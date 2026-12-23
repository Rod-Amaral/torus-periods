import TorusFiveArborPanelWeight
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

def Hits (d:ℕ) (Z:ℤ) (s:ZMod p) := ∃u:ℤ,Z=(p:ℤ)^d*u ∧ (u:ZMod p)=s

theorem Hits.congr {Z X:ℤ} (h:Hits d Z (r*(X:ZMod p))) :
    matchAt p d 0 r X Z := by
  obtain ⟨u,rfl,V⟩:=h
  have K:u ≡ (r.val:ℤ)*X [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using V
  rw [matchAt,show 0+1+d=d+1 by omega,pow_succ,mul_assoc]
  exact K.mul_left'

theorem out (J:j≠i) (E:Hits d (entry z j y-entry z i x) (r*(j-i))) :
    pay d r z i x j y=1 := by
  rw [pay,wt_out J x.val y.val 1]
  apply ite_eq_left
  apply Hits.congr
  simpa only [Int.cast_sub,Int.cast_natCast,put_cast] using E

theorem inside (J:y≠x) (E:Hits (d+1) (entry z i y-entry z i x) (r*(y-x))) :
    pay d r z i x i y=p := by
  obtain ⟨u,U,T⟩:=E
  have V:Exact p 0 ((y.val:ℤ)-x.val) := by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa using J.symm
  have M:matchAt p d 0 r ((y.val:ℤ)-x.val) ((p:ℤ)^d*u) :=
    Hits.congr ⟨u,rfl,by simpa using T⟩
  have D:(put i y.val:ℤ)-put i x.val=(p:ℤ)*(↑y.val-↑x.val):=by
    simp only [put, Nat.cast_add,Nat.cast_mul]
    ring
  rw [pay,D,U,pow_succ',mul_assoc,wt_step,wt_exact _ _ (by decide:0<1) V,
    ite_eq_left M,pow_zero,mul_one]

theorem exclusive (H:Feasible p 2 n z) (R:r≠0) (J:j≠i) (D:w≠x)
    (E:Hits d (entry z j y-entry z i x) (r*(j-i)))
    (B:Hits (d+1) (entry z i w-entry z i x) (r*(w-x))) : False := by
  have Y:=single_le_sum (f:=pay d r z i x j) (fun _ _=>Nat.zero_le _) (mem_univ y)
  have W:=single_le_sum (f:=pay d r z i x i) (fun _ _=>Nat.zero_le _) (mem_univ w)
  rw [out J E] at Y
  rw [inside D B] at W
  have K:= (add_le_add Y W).trans (two H R d i x J)
  omega

end Torus.Chain.Panel
