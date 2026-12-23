import TorusFiveCosetBase
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

theorem lin (P Q R:Layer (a+2)) (c:ℤ) :
    ∃ U:Layer (a+2), ∀ x:ℕ, U.z x≡P.z x+Q.z x-R.z x+c [ZMOD (2:ℤ)^(2*(a+2)-2)] := by
  induction a generalizing c with
  | zero => exact lin_basis P Q R c
  | succ a ih =>
    let s:=superpose P.signs Q.signs R.signs c
    let v:=combineSigns P.signs Q.signs R.signs c
    choose f good using fun i=>ih (P.branch i) (Q.branch i) (R.branch i) (s i/4)
    refine ⟨combine v f (by omega),?_⟩
    intro x
    have read (T:Layer (a+3)) (j:ZMod 2) (x:ℕ) :
        T.z (put j x)=(T.signs.val j).val+4*(T.branch j).z x := by
      exact (congrArg (fun A=>A.z (put j x)) T.join.symm).trans (mix_read _ _ _ _)
    rw [←put_self 2 x,read P,read Q,read R]
    let i:ZMod 2:=x
    change mix v f (put i (x/2)) ≡ _ [ZMOD _]
    rw [mix_read,show 2*(a+1+2)-2=2+(2*(a+2)-2) by omega,pow_add]
    change ((digit4 (s i)).val:ℤ)+_ ≡ _ [ZMOD (4:ℤ)*_]
    have big:4*(f i).z (x/2) ≡
        4*((P.branch i).z (x/2)+(Q.branch i).z (x/2)-(R.branch i).z (x/2)+s i/4)
        [ZMOD 4*(2:ℤ)^(2*(a+2)-2)] := (good i (x/2)).mul_left'
    rw [digit4_eq]
    refine (big.add_left _).trans ?_
    apply congrArg (fun x:ℤ=>x%(4*(2:ℤ)^(2*(a+2)-2)))
    have e:=Int.emod_add_mul_ediv (s i) 4
    dsimp only [s,superpose,i] at e ⊢
    linear_combination e

#print axioms lin
end Torus.Dyadic
