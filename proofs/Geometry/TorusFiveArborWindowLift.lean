import TorusFiveArborWindowFlex
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Two
local notation "B₂" => ZMod 2
variable {c f g:ι→ZMod 2} {W:Finset ι}

variable {s:ℕ} [Fintype ι] {g₀:ι→Point}
def LiftAt (r s b:ℕ) (g₀:ι→Point):Prop:=
  ∃f:ι→Point,Cap (r*2) (s*2^b) f ∧
    ∀i,(f i).1 ≡ (g₀ i).1 [ZMOD r] ∧ (f i).2 ≡ (g₀ i).2 [ZMOD s]

theorem liftAt_iff (co:(r*s).Coprime 2):
    LiftAt r s b g₀ ↔ ∃X,Fits (edges r s g₀) X univ b:=by
  constructor
  · rintro ⟨f,G,U⟩
    refine ⟨fun i=>(f i).1,(root (by decide:0<1)).mp ?_⟩
    apply (realize co (by decide:0<1) g₀).mpr
    exact ⟨f,G,fun i=>⟨(U i).1,(U i).2,Int.ModEq.refl _⟩⟩
  rintro ⟨X,T⟩
  obtain ⟨f,G,U⟩:=(realize (a:=1) (X:=X) (b:=b) co (by decide) g₀).mp
    ((root (by decide:0<1)).mpr T)
  exact ⟨f,G,fun i=>⟨(U i).1,(U i).2.1⟩⟩

theorem flexible_iff (co:(r*s).Coprime 2):
    (∃b,LiftAt r s b g₀) ↔ Hereditary (edges r s g₀) univ:=by
  constructor
  · rintro ⟨b,B⟩
    obtain ⟨X,T⟩:=(liftAt_iff co).mp B
    exact inherited T
  intro H
  by_cases L:Leaves (edges r s g₀) univ
  · exact ⟨0,(liftAt_iff co).mpr ⟨fun _=>0,blank L _ _⟩⟩
  obtain ⟨c,_,K,_⟩:=H _ (Subset.refl _) L
  have B:digit 2 (values c)=c:=by funext i;simp [values,digit]
  have C:Proper (edges r s g₀) univ (digit 2 (values c)):=by rwa [B]
  exact ⟨(univ:Finset ι).card-1,(liftAt_iff co).mpr ⟨_,finite C H (by omega)⟩⟩

omit [Fintype ι] in
theorem can_switch (H:Fits E X V b) (R:Proper E V (digit 2 Y)):
    Fits E Y V (V.card-1):=
  finite R (inherited H) (by omega)

omit [Fintype ι] in
theorem any_cut (H:Fits E X V b) (L:¬Uniform V f):
    ∀r,Fits E X (part V f r) (V.card-2):=by
  intro r
  have K:=smaller L r
  have S:part V f r⊆V:=filter_subset _ _
  have M:=down H S
  exact finite (side M.choose_spec) (inherited M) (by omega)

#print axioms flexible_iff
#print axioms can_switch

end Two

end Torus.Branch
