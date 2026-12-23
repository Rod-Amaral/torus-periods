import TorusFiveArborWindowFree
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Colors
local notation "F" => ZMod p
variable {c f g:ι→ZMod p} {W:Finset ι}

variable {s:ℕ} [Fintype ι] {g₀:ι→Point}
def LiftAt (p r s b:ℕ) (g₀:ι→Point):Prop:=
  ∃f:ι→Point,Cap (r*p) (s*p^b) f ∧
    ∀i,(f i).1 ≡ (g₀ i).1 [ZMOD r] ∧ (f i).2 ≡ (g₀ i).2 [ZMOD s]

theorem liftAt_iff (co:(r*s).Coprime p):
    LiftAt p r s b g₀ ↔ ∃X,Fits p (edges r s g₀) X univ b:=by
  constructor
  · rintro ⟨f,G,U⟩
    refine ⟨fun i=>(f i).1,(root (by decide:0<1)).mp ?_⟩
    apply (realize co (by decide:0<1) g₀).mpr
    exact ⟨f,by rwa [pow_one],fun i=>⟨(U i).1,(U i).2,Int.ModEq.refl _⟩⟩
  rintro ⟨X,T⟩
  obtain ⟨f,G,U⟩:=(realize (a:=1) (X:=X) (b:=b) co (by decide) g₀).mp
    ((root (by decide:0<1)).mpr T)
  exact ⟨f,by rwa [pow_one] at G,fun i=>⟨(U i).1,(U i).2.1⟩⟩


theorem hereditary_iff (co:(r*s).Coprime p):
    (∃b,LiftAt p r s b g₀) ↔ ∃c:ι→F,Hereditary (edges r s g₀) univ c:=by
  constructor
  · rintro ⟨b,B⟩
    obtain ⟨X,T⟩:=(liftAt_iff co).mp B
    exact ⟨_,inherited T⟩
  rintro ⟨c,H⟩
  have B:digit p (values c)=c:=by funext i;simp [values,digit]
  rw [←B] at H
  exact ⟨(univ:Finset ι).card-1,(liftAt_iff co).mpr ⟨_,finite H (by omega)⟩⟩

#print axioms hereditary_iff

end Colors

end Torus.Branch
