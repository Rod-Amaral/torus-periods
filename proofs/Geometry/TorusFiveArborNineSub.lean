import TorusFiveArborNineEight
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

/-- Eight consecutive local columns in a translated nine-by-nine subgroup. -/
theorem affine (E:Cap (r*9) (s*9) g) (f:ℕ→ι)
    (J:∀i:ℕ,i<8 → ∀j:ℕ,j<8 → i≠j → f i≠f j)
    (P:∀i:ℕ,i<8 → (g (f i)).1≡X+r*(i:ℤ) [ZMOD (r*9:ℕ)])
    (Q:∀i:ℕ,i<8 → (g (f i)).2≡Y+s*F i [ZMOD (s*9:ℕ)]):False:=by
  apply noEight F
  intro i I j H l L ij il jl A
  obtain ⟨x,y,u,v,P₁,Q₁,P₂,Q₂⟩:=A
  simp only [Nat.cast_ofNat] at P₁ Q₁ P₂ Q₂
  apply E _ _ _ (J i I j H ij) (J i I l L il) (J j H l L jl)
  have transform {h:ℕ} (a b:ℤ) {x u:ℤ} (T:a-b≡x*u [ZMOD 9]) (W:ℤ):
      W+h*a-(W+h*b)≡x*(h*u) [ZMOD (h*9:ℕ)]:=by
    rw [add_sub_add_left_eq_sub,←mul_sub,Int.natCast_mul,Nat.cast_ofNat,mul_left_comm x]
    exact T.mul_left'
  exact ⟨x,y,r*u,s*v,((P _ H).sub (P _ I)).trans (transform _ _ P₁ _),
    ((Q _ H).sub (Q _ I)).trans (transform _ _ Q₁ _),((P _ L).sub (P _ I)).trans (transform _ _ P₂ _),
    ((Q _ L).sub (Q _ I)).trans (transform _ _ Q₂ _)⟩

def sequence9 (x i:ℕ):Fin 9:=⟨(x+1+i)%9,by omega⟩

theorem start (S:Finset (Fin 9)) (H:7<S.card):
    ∃x:ℕ,∀i:ℕ,i<8 → sequence9 x i∈S:=by
  have B:(Sᶜ).card≤1:=by
    rw [card_compl,Fintype.card_fin]
    omega
  by_cases K:(Sᶜ).Nonempty
  · obtain ⟨x,X⟩:=K
    refine ⟨x.val,?_⟩
    intro i I
    by_contra P
    have V:=congrArg Fin.val (card_le_one.mp B _ X _ (mem_compl.mpr P))
    simp only [sequence9] at V
    omega
  exact ⟨0,fun _ _=>Classical.byContradiction (fun N=>K ⟨_,mem_compl.mpr N⟩)⟩

#print axioms affine
#print axioms start

end SquareNine

end Torus.Compression
