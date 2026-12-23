import TorusFiveArborTrailDirection
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

variable {ι:Type} {R:ι→ι→Prop} {E I:Finset ι}


def Pairs (R:ι→ι→Prop) (E:Finset ι) (k:ℕ) :=
  ∃f g:Fin k→ι,(∀i,f i∈E ∧ g i∈E ∧ R (f i) (g i)) ∧
    Function.Injective f ∧ Function.Injective g ∧ ∀i j,f i≠g j

theorem pairing (J:∀u,¬R u u)
    (A:∀I⊆E,b<I.card → ∃u∈I,∃v∈I,R u v) (L:2*k+b≤E.card+1) : Pairs R E k := by
  induction k generalizing E with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u,U,v,V,D⟩:=A E (Subset.refl _) (by omega)
    have N:u≠v:=fun h=>J v (h ▸ D)
    let T:=(E.erase u).erase v
    have X:v∈E.erase u:=mem_erase.mpr ⟨N.symm,V⟩
    have G:T⊆E:=(erase_subset _ _).trans (erase_subset _ _)
    have B:2*k+b≤T.card+1:=by
      unfold T
      rw [card_erase_of_mem X,card_erase_of_mem U]
      omega
    obtain ⟨f,g,P,Q,K,M⟩:=ih (fun I Y=>A _ (Y.trans G)) B
    have F (x:ι) (H:x∈T): x≠u ∧ x≠v:=
      ⟨(mem_erase.mp (mem_erase.mp H).2).1,(mem_erase.mp H).1⟩
    refine ⟨Fin.cons u f,Fin.cons v g,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero=>exact ⟨U,V,D⟩
      | succ i=>exact ⟨G (P i).1,G (P i).2.1,(P i).2.2⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · simp
      · exact fun H=>False.elim ((F _ (P _).1).1 H.symm)
      · exact fun H=>False.elim ((F _ (P _).1).1 H)
      exact fun H=>congrArg Fin.succ (Q H)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · simp
      · exact fun H=>False.elim ((F _ (P _).2.1).2 H.symm)
      · exact fun H=>False.elim ((F _ (P _).2.1).2 H)
      exact fun H=>congrArg Fin.succ (K H)
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact N
    · exact (F _ (P _).2.1).1.symm
    · exact (F _ (P _).1).2
    exact M _ _

end Torus.Chain.Canopy
