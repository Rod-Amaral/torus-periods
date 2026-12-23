import TorusFiveArborCrossGate
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

structure Twins (m:ℕ) (u v:ℤ→ℤ):Prop where
  left:Local m u
  right:Local m v
  swaps:∃t α β:ℤ,¬α≡β [ZMOD m] ∧ ∀x:ℤ,
    (u x=t*x+α ∧ v x=t*x+β) ∨ (u x=t*x+β ∧ v x=t*x+α)

theorem Twins.rev (A:Twins m u v):Twins m v u:=by
  obtain ⟨t,a,b,N,T⟩:=A.swaps
  exact ⟨A.right,A.left,t,a,b,N,fun x=>(T x).elim (fun E=>.inr E.symm) (fun E=>.inl E.symm)⟩

theorem flip_local (hp:p.Prime) (U:Local (p^a) u) (t α β:ℤ):
    Local (p^a) (fun i=>t*i+(if gate (p^a) u t α β i then α else β)) ∧
    Local (p^a) (fun i=>t*i+(if gate (p^a) u t α β i then β else α)):=by
  constructor <;> intro b D x y Q <;> apply (Q.mul_left t).add
  · by_cases T:α≡β [ZMOD b]
    · split_ifs <;>first|exact T|exact T.symm|exact .refl _
    rw [gate_eq (t:=t) hp U D Q T]
  · by_cases T:α≡β [ZMOD b]
    · split_ifs <;>first|exact T|exact T.symm|exact .refl _
    rw [gate_eq (t:=t) hp U D Q T]

theorem through (hp:p.Prime) (U:Local (p^a) u) (x y z:ℤ):
    (∃t c:ℤ, u x≡t*x+c [ZMOD ↑(p^a:ℕ)] ∧ u y≡t*y+c [ZMOD ↑(p^a:ℕ)] ∧
       u z≡t*z+c [ZMOD ↑(p^a:ℕ)]) ∨
    ∃g h:ℤ→ℤ,Twins (p^a) g h ∧ u x≡g x [ZMOD ↑(p^a:ℕ)] ∧
       u y≡g y [ZMOD ↑(p^a:ℕ)] ∧ u z≡g z [ZMOD ↑(p^a:ℕ)]:=by
  obtain ⟨t,α,X,Y⟩:=line_two U x y
  let β:=u z-t*z
  have Z:u z=t*z+β:=by unfold β;ring
  by_cases N:α≡β [ZMOD ↑(p^a:ℕ)]
  · exact .inl ⟨t,α,X,Y,by rw [Z];exact N.symm.add_left _⟩
  have P {w:ℤ} (T:u w≡t*w+α [ZMOD ↑(p^a:ℕ)]):gate (p^a) u t α β w:=by
    intro d D W
    exact Int.ModEq.add_left_cancel' _ ((T.of_dvd (Int.natCast_dvd_natCast.mpr D)).symm.trans W)
  have V:¬gate (p^a) u t α β z:=fun G=>N (G _ (dvd_refl _) (by rw [Z]))
  obtain ⟨A,B⟩:=flip_local hp U t α β
  refine .inr ⟨_,_,⟨A,B,t,α,β,N,?_⟩,?_,?_,?_⟩
  · intro w
    split <;>simp
  · simpa only [ite_eq_left (P X)] using X
  · simpa only [ite_eq_left (P Y)] using Y
  · rw [ite_eq_right V,Z]

end Crossing

end Torus.Projection.Energy.Fill
