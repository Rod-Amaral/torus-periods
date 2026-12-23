import TorusFiveShapeSets
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

def digit4 (u:ℤ) : Fin 4 := ⟨(u%4).toNat,by omega⟩

theorem digit4_eq (u:ℤ) : ((digit4 u).val:ℤ)=u%4:=by
  simp only [digit4]
  omega

theorem lin_basis (P Q R:Layer 2) (c:ℤ) :
    ∃ U:Layer 2, ∀ x:ℕ, U.z x≡P.z x+Q.z x-R.z x+c [ZMOD 4] := by
  obtain ⟨⟨a,b⟩,rfl⟩:=baseEquiv.surjective P
  obtain ⟨⟨d,e⟩,rfl⟩:=baseEquiv.surjective Q
  obtain ⟨⟨m,n⟩,rfl⟩:=baseEquiv.surjective R
  let A:ℤ:=(a.val:ℤ)+d.val-m.val+c
  let B:ℤ:=(b.val:ℤ)+e.val-n.val+c
  refine ⟨base (digit4 A) (digit4 B),?_⟩
  intro x
  change quartet _ _ _ ≡ quartet a b x + quartet d e x - quartet m n x+c [ZMOD 4]
  have aa:((digit4 A).val:ℤ) ≡ A [ZMOD 4]:=by rw [digit4_eq];exact Int.emod_emod _ _
  have bb:((digit4 B).val:ℤ) ≡ B [ZMOD 4]:=by rw [digit4_eq];exact Int.emod_emod _ _
  have dv:= ((bb.sub aa).mul_right ((x%4:ℕ):ℤ))
  have t (u v:Fin 4) : quartet u v x ≡
      (u.val:ℤ)+((v.val:ℤ)-u.val)*(x%4:ℕ)+2*((x%4/2:ℕ):ℤ) [ZMOD 4] := Int.emod_emod _ _
  refine (t _ _).trans (((aa.add dv).add_right _).trans ?_)
  refine Int.ModEq.trans ?_ ((((t a b).add (t d e)).sub (t m n)).add_right c).symm
  dsimp only [A,B]
  apply congrArg (fun x:ℤ=>x%4)
  ring

def superpose (P Q R:Sign) (c:ℤ) (i:ZMod 2) : ℤ :=
  ((P.val i).val:ℤ)+(Q.val i).val-(R.val i).val+c

def combineSigns (P Q R:Sign) (c:ℤ) : Sign := by
  refine ⟨fun i=>digit4 (superpose P Q R c i),?_⟩
  have p := P.property
  have q := Q.property
  have r := R.property
  simp only [digit4,superpose]
  omega

#print axioms lin_basis
end Torus.Dyadic
